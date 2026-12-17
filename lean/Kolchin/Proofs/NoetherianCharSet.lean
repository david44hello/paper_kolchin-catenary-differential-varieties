-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.NoetherianBasic
public import Kolchin.Proofs.NoetherianPoly
public import Kolchin.Defs.JetOrder
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.WellQuasiOrder

/-!
# Characteristic sets of prime differential ideals (Ritt–Raudenbush)

For a prime ideal `P` of `DiffPoly m n U` stable under the derivations `dpoly i` (`U` a field of
characteristic zero) we build a finite `C ⊆ P` greedily: at each step adjoin an element of `P` of
least rank (leader, then degree in the leader) among the nonzero elements reduced with respect to
what was chosen so far. The leaders form a sequence with no element a derivative of an earlier one,
so by Dickson's lemma the process stops (`exists_stable`). Initials and separants of the chosen
elements are not in `P` (`Inv.noinit`). Pseudo-division with respect to the highest reducible
variable then shows that every common zero of `C` where the product `H` of the initials and
separants does not vanish is a zero of all of `P` (`reduction`). This is `charSetProperty`.
-/

@[expose] public section

namespace Kolchin

universe u

open MvPolynomial

/-! The internals live in `Kolchin.RittRaudenbush`, to keep short names (`lead`, `rank`, `init`,
`sep`, ...) out of the main namespace. -/

namespace RittRaudenbush

/-! ## A ranking of the jet variables -/

section Ranking

variable {m n : ℕ}

/-- The jet variables `∂^I X_j`, as pairs `(j, I)`. -/
abbrev JVar (m n : ℕ) : Type := Fin n × (Fin m → ℕ)

/-- The ranking key: the multi-index in lexicographic order, then the coordinate. -/
def rkey (w : JVar m n) : Lex (Fin m → ℕ) ×ₗ Fin n := toLex (toLex w.2, w.1)

theorem rkey_injective : Function.Injective (rkey (m := m) (n := n)) := by
  intro a b h
  have h' : (toLex a.2, a.1) = (toLex b.2, b.1) := toLex.injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.2 (toLex.injective h'.1)

/-- `w` is a proper derivative of `v`. -/
def IsPDeriv (v w : JVar m n) : Prop := v.1 = w.1 ∧ v.2 ≤ w.2 ∧ v.2 ≠ w.2

theorem rkey_lt_of_isPDeriv {v w : JVar m n} (h : IsPDeriv v w) : rkey v < rkey w := by
  unfold rkey
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl (Pi.toLex_strictMono (lt_of_le_of_ne h.2.1 h.2.2))

theorem isPDeriv_dvar (i : Fin m) (w : JVar m n) : IsPDeriv w (dvar i w) := by
  refine ⟨rfl, fun j => by simp [dvar], fun h => ?_⟩
  have := congrFun h i
  simp [dvar] at this

theorem rkey_lt_dvar (i : Fin m) (w : JVar m n) : rkey w < rkey (dvar i w) :=
  rkey_lt_of_isPDeriv (isPDeriv_dvar i w)

theorem rkey_dvar_lt {v w : JVar m n} (i : Fin m) (h : rkey v < rkey w) :
    rkey (dvar i v) < rkey (dvar i w) := by
  show toLex (toLex (v.2 + Pi.single i 1), v.1) < toLex (toLex (w.2 + Pi.single i 1), w.1)
  unfold rkey at h
  rw [Prod.Lex.toLex_lt_toLex] at h ⊢
  dsimp only at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · left
    rw [toLex_add, toLex_add]
    exact add_lt_add_of_lt_of_le h le_rfl
  · right
    refine ⟨?_, h2⟩
    rw [toLex_add, toLex_add, h1]

/-- Dickson's lemma for jet variables. -/
theorem exists_le_der (f : ℕ → JVar m n) :
    ∃ a b, a < b ∧ (f a).1 = (f b).1 ∧ (f a).2 ≤ (f b).2 := by
  have h1 : WellQuasiOrdered (fun x y : Fin m → ℕ => x ≤ y) :=
    WellQuasiOrderedLE.wqo (α := Fin m → ℕ)
  haveI : Std.Refl (fun x y : Fin n => x = y) := ⟨fun _ => rfl⟩
  have h2 : WellQuasiOrdered (fun x y : Fin n => x = y) := Finite.wellQuasiOrdered _
  obtain ⟨a, b, hab, h⟩ := (h1.prod h2) (fun k => ((f k).2, (f k).1))
  exact ⟨a, b, hab, h.2, h.1⟩

end Ranking

/-! ## Structure of the derivatives of a differential polynomial -/

section Structure

variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

theorem vars_coeffDer_subset (i : Fin m) (p : DiffPoly m n U) : (coeffDer i p).vars ⊆ p.vars := by
  intro y hy
  rw [mem_vars_iff_mem_support] at hy ⊢
  obtain ⟨t, ht, hyt⟩ := hy
  refine ⟨t, ?_, hyt⟩
  rw [mem_support_iff] at ht ⊢
  intro h0
  apply ht
  rw [coeff_coeffDer, h0, map_zero]

private theorem derivation_sum_apply {A : Type*} [CommRing A] [Algebra U A] {ι : Type*}
    (s : Finset ι) (D : ι → Derivation U A A) (f : A) :
    (∑ y ∈ s, D y) f = ∑ y ∈ s, D y f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem varDer_eq_sum (i : Fin m) (p : DiffPoly m n U) :
    varDer i p = ∑ y ∈ p.vars, X (dvar i y) * pderiv y p := by
  classical
  have hX : ∀ z ∈ p.vars, varDer i (X z) =
      (∑ y ∈ p.vars, (X (dvar i y) : DiffPoly m n U) •
        (pderiv (R := U) y : Derivation U (DiffPoly m n U) (DiffPoly m n U))) (X z) := by
    intro z hz
    rw [varDer, mkDerivation_X, derivation_sum_apply, Finset.sum_eq_single z]
    · simp [pderiv_X_self]
    · intro b _ hbz
      rw [Derivation.smul_apply, pderiv_X_of_ne (Ne.symm hbz), smul_zero]
    · intro h
      exact absurd hz h
  rw [derivation_eq_of_forall_mem_vars hX, derivation_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem dpoly_sub_eq (i : Fin m) (f : DiffPoly m n U) (u : JVar m n) :
    dpoly i f - pderiv u f * X (dvar i u) =
      coeffDer i f + ∑ y ∈ f.vars.erase u, X (dvar i y) * pderiv y f := by
  classical
  rw [dpoly, varDer_eq_sum]
  by_cases hu : u ∈ f.vars
  · rw [← Finset.add_sum_erase _ _ hu]
    ring
  · rw [pderiv_eq_zero_of_notMem_vars hu, Finset.erase_eq_of_notMem hu]
    ring

/-- If every variable of `f` has rank at most `u`, then `dpoly i f` is
`(∂f/∂u) · ∂ᵢu` plus terms in variables of rank below `∂ᵢu`. -/
theorem vars_dpoly_split (i : Fin m) (f : DiffPoly m n U) (u : JVar m n)
    (hf : ∀ y ∈ f.vars, rkey y ≤ rkey u) :
    ∀ y ∈ (dpoly i f - pderiv u f * X (dvar i u)).vars, rkey y < rkey (dvar i u) := by
  classical
  rw [dpoly_sub_eq]
  intro y hy
  rcases Finset.mem_union.1 (vars_add_subset _ _ hy) with h | h
  · exact lt_of_le_of_lt (hf y (vars_coeffDer_subset i f h)) (rkey_lt_dvar i u)
  · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h)
    have hzu : rkey z < rkey u := lt_of_le_of_ne (hf z (Finset.mem_of_mem_erase hz))
      (fun e => Finset.ne_of_mem_erase hz (rkey_injective e))
    rcases Finset.mem_union.1 (vars_mul _ _ hyz) with h' | h'
    · rw [vars_X, Finset.mem_singleton] at h'
      rw [h']
      exact rkey_dvar_lt i hzu
    · exact lt_of_le_of_lt (hf y (vars_pderiv_subset z f h')) (rkey_lt_dvar i u)

/-- `g` lies in every differential ideal containing `c` and vanishes wherever `c` does. -/
def DiffConseq (c g : DiffPoly m n U) : Prop :=
  (∀ P : Ideal (DiffPoly m n U), (∀ (i : Fin m), ∀ p ∈ P, dpoly i p ∈ P) → c ∈ P → g ∈ P) ∧
    ∀ x : Fin n → U, evalJet (R := U) x c = 0 → evalJet (R := U) x g = 0

theorem DiffConseq.refl (c : DiffPoly m n U) : DiffConseq c c :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem DiffConseq.dpoly {c g : DiffPoly m n U} (h : DiffConseq c g) (i : Fin m) :
    DiffConseq c (dpoly i g) :=
  ⟨fun P hP hc => hP i g (h.1 P hP hc), fun x hx => by rw [evalJet_dpoly, h.2 x hx, map_zero]⟩

/-- Every proper derivative `w` of the leader `v` of `c` is the leader of a differential
consequence of `c` that is linear in `w` with coefficient the separant. -/
theorem deriv_structure (c : DiffPoly m n U) (v : JVar m n)
    (hc : ∀ y ∈ c.vars, rkey y ≤ rkey v) :
    ∀ (k : ℕ) (δ : Fin m → ℕ), δ ≠ 0 → ∑ j, δ j ≤ k →
      ∃ g T : DiffPoly m n U, DiffConseq c g ∧
        g = pderiv v c * X ((v.1, v.2 + δ) : JVar m n) + T ∧
        ∀ y ∈ T.vars, rkey y < rkey ((v.1, v.2 + δ) : JVar m n) := by
  intro k
  induction k with
  | zero =>
    intro δ hδ hs
    exfalso
    apply hδ
    funext j
    exact (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hs)) j (Finset.mem_univ j)
  | succ k ih =>
    intro δ hδ hs
    obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hδ (funext h)
    obtain ⟨δ', hδ'⟩ : ∃ δ' : Fin m → ℕ, δ' = δ - Pi.single i 1 := ⟨_, rfl⟩
    have hδeq : δ = δ' + Pi.single i 1 := by
      funext j
      rw [hδ']
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Pi.single_apply, hj]
    have hsum : ∑ j, δ' j ≤ k := by
      have : ∑ j, δ j = ∑ j, δ' j + 1 := by
        rw [hδeq]
        simp [Finset.sum_add_distrib]
      omega
    have hw : ((v.1, v.2 + δ) : JVar m n) = dvar i (v.1, v.2 + δ') := by
      simp [dvar, hδeq, add_assoc]
    rw [hw]
    by_cases h0 : δ' = 0
    · have hv : ((v.1, v.2 + δ') : JVar m n) = v := by simp [h0]
      rw [hv]
      exact ⟨dpoly i c, dpoly i c - pderiv v c * X (dvar i v), (DiffConseq.refl c).dpoly i,
        by ring, vars_dpoly_split i c v hc⟩
    · obtain ⟨g, T, hDC, hg, hT⟩ := ih δ' h0 hsum
      obtain ⟨w', hw'⟩ : ∃ w' : JVar m n, w' = (v.1, v.2 + δ') := ⟨_, rfl⟩
      rw [← hw'] at hg hT ⊢
      have hvw : rkey v < rkey w' := by
        rw [hw']
        refine rkey_lt_of_isPDeriv ⟨rfl, fun j => by simp, fun e => h0 (funext fun j => ?_)⟩
        have := congrFun e j
        simp only [Pi.add_apply] at this
        simp only [Pi.zero_apply]
        omega
      have hSv : ∀ y ∈ (pderiv v c).vars, rkey y < rkey w' :=
        fun y hy => lt_of_le_of_lt (hc y (vars_pderiv_subset v c hy)) hvw
      have hgw : ∀ y ∈ g.vars, rkey y ≤ rkey w' := by
        intro y hy
        rw [hg] at hy
        rcases Finset.mem_union.1 (vars_add_subset _ _ hy) with h | h
        · rcases Finset.mem_union.1 (vars_mul _ _ h) with h' | h'
          · exact (hSv y h').le
          · rw [vars_X, Finset.mem_singleton] at h'
            rw [h']
        · exact (hT y h).le
      have hpd : pderiv w' g = pderiv v c := by
        have h1 : w' ∉ (pderiv v c).vars := fun h => lt_irrefl _ (hSv w' h)
        have h2 : w' ∉ T.vars := fun h => lt_irrefl _ (hT w' h)
        rw [hg, map_add, pderiv_mul, pderiv_X_self, pderiv_eq_zero_of_notMem_vars h1,
          pderiv_eq_zero_of_notMem_vars h2]
        ring
      refine ⟨dpoly i g, dpoly i g - pderiv w' g * X (dvar i w'), hDC.dpoly i, ?_,
        vars_dpoly_split i g w' hgw⟩
      rw [hpd]
      ring

end Structure

/-! ## The greedy characteristic set -/

section CharSet

variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U] [NeZero n]

/-- The leader: the variable of highest rank (a junk value for constants). -/
noncomputable def lead (f : DiffPoly m n U) : JVar m n :=
  if h : f.vars.Nonempty then (f.vars.exists_max_image rkey h).choose
  else (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, 0)

theorem lead_spec {f : DiffPoly m n U} (h : f.vars.Nonempty) :
    lead f ∈ f.vars ∧ ∀ y ∈ f.vars, rkey y ≤ rkey (lead f) := by
  rw [lead, dif_pos h]
  exact (f.vars.exists_max_image rkey h).choose_spec

/-- The rank: the leader, then the degree in the leader. -/
noncomputable def rank (f : DiffPoly m n U) : WithBot (Lex (Fin m → ℕ) ×ₗ Fin n) ×ₗ ℕ :=
  if f.vars.Nonempty then toLex ((rkey (lead f) : WithBot _), degreeOf (lead f) f)
  else toLex (⊥, 0)

theorem rank_lt_rank {f g : DiffPoly m n U} (hf : f.vars.Nonempty) (hgf : g.vars ⊆ f.vars)
    (h : lead f ∉ g.vars ∨ degreeOf (lead f) g < degreeOf (lead f) f) : rank g < rank f := by
  obtain ⟨_, hmax⟩ := lead_spec hf
  unfold rank
  rw [if_pos hf]
  split_ifs with hg
  · obtain ⟨hlg, hmaxg⟩ := lead_spec hg
    have hle : rkey (lead g) ≤ rkey (lead f) := hmax _ (hgf hlg)
    rw [Prod.Lex.toLex_lt_toLex]
    by_cases hin : lead f ∈ g.vars
    · have heq : lead g = lead f := rkey_injective (le_antisymm hle (hmaxg _ hin))
      right
      rw [heq]
      exact ⟨rfl, h.resolve_left (not_not.2 hin)⟩
    · left
      refine WithBot.coe_lt_coe.2 (lt_of_le_of_ne hle fun e => hin ?_)
      rw [← rkey_injective e]
      exact hlg
  · rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (WithBot.bot_lt_coe _)

theorem rkey_lead_le_of_rank_le {c f : DiffPoly m n U} (hc : c.vars.Nonempty)
    (hf : f.vars.Nonempty) (h : rank c ≤ rank f) : rkey (lead c) ≤ rkey (lead f) := by
  unfold rank at h
  rw [if_pos hc, if_pos hf, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact WithBot.coe_le_coe.1 h.le
  · exact (WithBot.coe_inj.1 h.1).le

theorem rank_lt_of_lead_eq {c f : DiffPoly m n U} (hc : c.vars.Nonempty) (hf : f.vars.Nonempty)
    (he : lead f = lead c) (hd : degreeOf (lead c) f < degreeOf (lead c) c) :
    rank f < rank c := by
  unfold rank
  rw [if_pos hc, if_pos hf, Prod.Lex.toLex_lt_toLex, he]
  exact Or.inr ⟨rfl, hd⟩

/-- `f` is reduced with respect to `c`: no proper derivative of the leader of `c` occurs in `f`,
and the degree of `f` in that leader is below that of `c`. -/
def Reduced (c f : DiffPoly m n U) : Prop :=
  (∀ y ∈ f.vars, ¬ IsPDeriv (lead c) y) ∧ degreeOf (lead c) f < degreeOf (lead c) c

theorem Reduced.mono {c f g : DiffPoly m n U} (h : Reduced c f) (hv : g.vars ⊆ f.vars)
    (hd : ∀ y, degreeOf y g ≤ degreeOf y f) : Reduced c g :=
  ⟨fun y hy => h.1 y (hv hy), lt_of_le_of_lt (hd _) h.2⟩

/-- The initial: the coefficient of the top power of the leader. -/
noncomputable def init (c : DiffPoly m n U) : DiffPoly m n U :=
  topCoeff c (lead c) (degreeOf (lead c) c)

/-- The separant: the partial derivative in the leader. -/
noncomputable def sep (c : DiffPoly m n U) : DiffPoly m n U := pderiv (lead c) c

theorem rank_init_lt {c : DiffPoly m n U} (hc : c.vars.Nonempty) : rank (init c) < rank c :=
  rank_lt_rank hc (vars_topCoeff_subset _ _ _) (Or.inl (notMem_vars_topCoeff _ _))

theorem rank_sep_lt {c : DiffPoly m n U} (hc : c.vars.Nonempty) : rank (sep c) < rank c :=
  rank_lt_rank hc (vars_pderiv_subset _ _) (Or.inr (degreeOf_pderiv_lt _ _ (lead_spec hc).1))

theorem init_ne_zero {c : DiffPoly m n U} (hc : c.vars.Nonempty) : init c ≠ 0 :=
  topCoeff_ne_zero _ _ (lead_spec hc).1

theorem sep_ne_zero [CharZero U] {c : DiffPoly m n U} (hc : c.vars.Nonempty) : sep c ≠ 0 :=
  pderiv_ne_zero _ _ (lead_spec hc).1

theorem vars_nonempty_of_mem {P : Ideal (DiffPoly m n U)} (hP : P ≠ ⊤) {f : DiffPoly m n U}
    (hf : f ∈ P) (h0 : f ≠ 0) : f.vars.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  rw [vars_eq_empty_iff_eq_C] at he
  apply hP
  apply Ideal.eq_top_of_isUnit_mem _ hf
  rw [he]
  apply IsUnit.map C
  refine isUnit_iff_ne_zero.2 fun ha => h0 ?_
  rw [he, ha, map_zero]

variable (P : Ideal (DiffPoly m n U))

/-- Candidates: the nonzero elements of `P` reduced with respect to every element of `C`. -/
def cand (C : Finset (DiffPoly m n U)) : Set (DiffPoly m n U) :=
  {f | f ∈ P ∧ f ≠ 0 ∧ ∀ c ∈ C, Reduced c f}

theorem cand_anti {C C' : Finset (DiffPoly m n U)} (h : C ⊆ C') : cand P C' ⊆ cand P C :=
  fun _ hf => ⟨hf.1, hf.2.1, fun c hc => hf.2.2 c (h hc)⟩

/-- One greedy step: adjoin a candidate of least rank, if there is one. -/
noncomputable def nextSet (C : Finset (DiffPoly m n U)) : Finset (DiffPoly m n U) := by
  classical
  exact if h : (cand P C).Nonempty then insert (Function.argminOn rank (cand P C) h) C else C

/-- The greedy sequence. -/
noncomputable def seqSet (k : ℕ) : Finset (DiffPoly m n U) := (nextSet P)^[k] ∅

/-- The invariants of the greedy construction. -/
structure Inv (C : Finset (DiffPoly m n U)) : Prop where
  sub : ∀ c ∈ C, c ∈ P
  ne : ∀ c ∈ C, c.vars.Nonempty
  minr : ∀ c ∈ C, ∀ f ∈ cand P C, rank c ≤ rank f
  pair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → lead c ≠ lead c' ∧ ¬ IsPDeriv (lead c) (lead c')
  noinit : ∀ c ∈ C, init c ∉ P ∧ sep c ∉ P

theorem mem_nextSet {C : Finset (DiffPoly m n U)} (hne : (cand P C).Nonempty)
    (c : DiffPoly m n U) :
    c ∈ nextSet P C ↔ c = Function.argminOn rank (cand P C) hne ∨ c ∈ C := by
  classical
  rw [nextSet, dif_pos hne]
  simp only [Finset.mem_insert]

theorem inv_nextSet [CharZero U] (hP : P.IsPrime) {C : Finset (DiffPoly m n U)}
    (hI : Inv P C) : Inv P (nextSet P C) := by
  by_cases hne : (cand P C).Nonempty
  swap
  · have : nextSet P C = C := by rw [nextSet, dif_neg hne]
    rw [this]
    exact hI
  obtain ⟨f, hfdef⟩ : ∃ f, f = Function.argminOn rank (cand P C) hne := ⟨_, rfl⟩
  have hmem : ∀ c, c ∈ nextSet P C ↔ c = f ∨ c ∈ C := by
    intro c
    rw [mem_nextSet P hne, hfdef]
  have hfc : f ∈ cand P C := hfdef ▸ Function.argminOn_mem _ _ hne
  have hfmin : ∀ g ∈ cand P C, rank f ≤ rank g := by
    intro g hg
    rw [hfdef]
    exact not_lt.1 (Function.not_lt_argminOn rank (cand P C) hg)
  have hfne : f.vars.Nonempty := vars_nonempty_of_mem hP.ne_top hfc.1 hfc.2.1
  have hsub : C ⊆ nextSet P C := fun c hc => (hmem c).2 (Or.inr hc)
  have hnew : ∀ c ∈ C, lead f ≠ lead c ∧ ¬ IsPDeriv (lead c) (lead f) ∧
      ¬ IsPDeriv (lead f) (lead c) := by
    intro c hc
    have hred := hfc.2.2 c hc
    have hcf := hI.minr c hc f hfc
    have hcne := hI.ne c hc
    refine ⟨fun e => ?_, fun hpd => hred.1 _ (lead_spec hfne).1 hpd, fun hpd => ?_⟩
    · exact absurd hcf (not_le.2 (rank_lt_of_lead_eq hcne hfne e hred.2))
    · exact absurd (rkey_lead_le_of_rank_le hcne hfne hcf) (not_le.2 (rkey_lt_of_isPDeriv hpd))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases (hmem c).1 hc with rfl | hc
    exacts [hfc.1, hI.sub c hc]
  · intro c hc
    rcases (hmem c).1 hc with rfl | hc
    exacts [hfne, hI.ne c hc]
  · intro c hc g hg
    have hg' := cand_anti P hsub hg
    rcases (hmem c).1 hc with rfl | hc
    exacts [hfmin g hg', hI.minr c hc g hg']
  · intro c hc c' hc' hcc
    rcases (hmem c).1 hc with rfl | hc <;> rcases (hmem c').1 hc' with rfl | hc'
    · exact absurd rfl hcc
    · exact ⟨(hnew c' hc').1, (hnew c' hc').2.2⟩
    · exact ⟨fun e => (hnew c hc).1 e.symm, (hnew c hc).2.1⟩
    · exact hI.pair c hc c' hc' hcc
  · intro c hc
    rcases (hmem c).1 hc with rfl | hc
    · constructor
      · intro hm
        have hcand : init c ∈ cand P C := ⟨hm, init_ne_zero hfne, fun c' hc' =>
          (hfc.2.2 c' hc').mono (vars_topCoeff_subset _ _ _) (degreeOf_topCoeff_le _ _ _)⟩
        exact absurd (hfmin _ hcand) (not_le.2 (rank_init_lt hfne))
      · intro hm
        have hcand : sep c ∈ cand P C := ⟨hm, sep_ne_zero hfne, fun c' hc' =>
          (hfc.2.2 c' hc').mono (vars_pderiv_subset _ _) (fun y => degreeOf_pderiv_le _ y _)⟩
        exact absurd (hfmin _ hcand) (not_le.2 (rank_sep_lt hfne))
    · exact hI.noinit c hc

theorem inv_seqSet [CharZero U] (hP : P.IsPrime) (k : ℕ) : Inv P (seqSet P k) := by
  induction k with
  | zero => exact ⟨by simp [seqSet], by simp [seqSet], by simp [seqSet], by simp [seqSet],
      by simp [seqSet]⟩
  | succ k ih =>
    rw [seqSet, Function.iterate_succ_apply']
    exact inv_nextSet P hP ih

/-- The greedy construction stops (Dickson's lemma). -/
theorem exists_stable [CharZero U] (hP : P.IsPrime) :
    ∃ N, ¬ (cand P (seqSet P N)).Nonempty := by
  by_contra hall
  push Not at hall
  let pk : ℕ → DiffPoly m n U := fun k => Function.argminOn rank (cand P (seqSet P k)) (hall k)
  have hpk : ∀ k, pk k ∈ cand P (seqSet P k) := fun k => Function.argminOn_mem _ _ _
  have hstep : ∀ k c, c ∈ seqSet P (k + 1) ↔ c = pk k ∨ c ∈ seqSet P k := by
    intro k c
    rw [seqSet, Function.iterate_succ_apply']
    exact mem_nextSet P (hall k) c
  have hmono : ∀ k l, k ≤ l → ∀ c ∈ seqSet P k, c ∈ seqSet P l := by
    intro k l hkl
    induction hkl with
    | refl => exact fun c hc => hc
    | step _ ih => exact fun c hc => (hstep _ c).2 (Or.inr (ih c hc))
  have hnot : ∀ k, pk k ∉ seqSet P k := by
    intro k hm
    exact lt_irrefl _ ((hpk k).2.2 (pk k) hm).2
  have hin : ∀ k, pk k ∈ seqSet P (k + 1) := fun k => (hstep k _).2 (Or.inl rfl)
  obtain ⟨a, b, hab, h1, h2⟩ := exists_le_der (fun k => lead (pk k))
  have ha : pk a ∈ seqSet P (b + 1) := hmono (a + 1) (b + 1) (by omega) _ (hin a)
  have hab' : pk a ≠ pk b := by
    intro e
    apply hnot b
    rw [← e]
    exact hmono (a + 1) b hab _ (hin a)
  obtain ⟨hl, hpd⟩ := (inv_seqSet P hP (b + 1)).pair _ ha _ (hin b) hab'
  by_cases heq : (lead (pk a)).2 = (lead (pk b)).2
  · exact hl (Prod.ext h1 heq)
  · exact hpd ⟨h1, h2, heq⟩

/-- A variable of `p` that can be lowered by pseudo-division with an element of `C`. -/
def Reducible (C : Finset (DiffPoly m n U)) (y : JVar m n) (p : DiffPoly m n U) : Prop :=
  y ∈ p.vars ∧ ∃ c ∈ C, IsPDeriv (lead c) y ∨ (y = lead c ∧ degreeOf (lead c) c ≤ degreeOf y p)

/-- Reduction: on the common zeros of `C` where no initial or separant vanishes, all of `P`
vanishes. -/
theorem reduction (hD : ∀ (i : Fin m), ∀ p ∈ P, dpoly i p ∈ P) {C : Finset (DiffPoly m n U)}
    (hI : Inv P C) (hstab : ∀ f ∈ P, f ≠ 0 → ∃ c ∈ C, ¬ Reduced c f)
    (x : Fin n → U) (hCx : ∀ c ∈ C, evalJet (R := U) x c = 0)
    (hH : ∀ c ∈ C, evalJet (R := U) x (init c) ≠ 0 ∧ evalJet (R := U) x (sep c) ≠ 0) :
    ∀ p ∈ P, evalJet (R := U) x p = 0 := by
  classical
  let μ : DiffPoly m n U → WithBot (Lex (Fin m → ℕ) ×ₗ Fin n) :=
    fun q => ((q.vars.filter (fun y => Reducible C y q)).image rkey).max
  intro p
  refine (InvImage.wf μ wellFounded_lt).induction p
    (C := fun p => p ∈ P → evalJet (R := U) x p = 0) ?_
  intro p ih hp
  by_cases hex : ∃ y, Reducible C y p
  swap
  · push Not at hex
    by_contra hpx
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hpx (map_zero _)
    obtain ⟨c, hc, hnr⟩ := hstab p hp hp0
    apply hnr
    refine ⟨fun y hy hpd => hex y ⟨hy, c, hc, Or.inl hpd⟩, ?_⟩
    by_contra hge
    push Not at hge
    have hcv := (lead_spec (hI.ne c hc)).1
    have hlc : lead c ∈ p.vars := mem_vars_iff_degreeOf_pos.2
      (lt_of_lt_of_le (mem_vars_iff_degreeOf_pos.1 hcv) hge)
    exact hex (lead c) ⟨hlc, c, hc, Or.inr ⟨rfl, hge⟩⟩
  have hne : (p.vars.filter (fun y => Reducible C y p)).Nonempty := by
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, Finset.mem_filter.2 ⟨hy.1, hy⟩⟩
  obtain ⟨w, hwF, hwmax⟩ := Finset.exists_max_image _ rkey hne
  have hwR : Reducible C w p := (Finset.mem_filter.1 hwF).2
  have hmax : ∀ y, Reducible C y p → rkey y ≤ rkey w :=
    fun y hy => hwmax y (Finset.mem_filter.2 ⟨hy.1, hy⟩)
  have hμp : ((rkey w : Lex (Fin m → ℕ) ×ₗ Fin n) : WithBot _) ≤ μ p :=
    Finset.le_max (Finset.mem_image_of_mem _ hwF)
  have finish : ∀ (a g r Q : DiffPoly m n U) (e : ℕ), evalJet (R := U) x a ≠ 0 →
      evalJet (R := U) x g = 0 → g ∈ P → a ^ e * p = Q * g + r →
      (∀ y, Reducible C y r → rkey y < rkey w) → evalJet (R := U) x p = 0 := by
    intro a g r Q e ha hg hgP heq hr
    have hrP : r ∈ P := by
      have hr' : r = a ^ e * p - Q * g := by rw [heq]; ring
      rw [hr']
      exact P.sub_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hgP)
    have hμr : μ r < μ p := by
      refine lt_of_lt_of_le ?_ hμp
      show ((r.vars.filter (fun y => Reducible C y r)).image rkey).max < _
      rcases ((r.vars.filter (fun y => Reducible C y r)).image rkey).eq_empty_or_nonempty
        with he | he
      · rw [he, Finset.max_empty]
        exact WithBot.bot_lt_coe _
      · obtain ⟨k₀, hk₀⟩ := Finset.max_of_nonempty he
        rw [hk₀]
        obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_max hk₀)
        exact WithBot.coe_lt_coe.2 (hr y (Finset.mem_filter.1 hyF).2)
    have hr0 := ih r hμr hrP
    have hev := congrArg (evalJet (R := U) x) heq
    rw [map_mul, map_pow, map_add, map_mul, hg, hr0, mul_zero, add_zero] at hev
    exact (mul_eq_zero.1 hev).resolve_left (pow_ne_zero _ ha)
  obtain ⟨-, c, hc, hcase⟩ := hwR
  have hcne := hI.ne c hc
  obtain ⟨hlc, hlmax⟩ := lead_spec hcne
  rcases hcase with hpd | ⟨hwl, -⟩
  · -- `w` is a proper derivative of the leader of `c`
    obtain ⟨δ, hδ⟩ : ∃ δ : Fin m → ℕ, δ = w.2 - (lead c).2 := ⟨_, rfl⟩
    have hδ0 : δ ≠ 0 := by
      intro h0
      apply hpd.2.2
      funext j
      have hj := congrFun h0 j
      rw [hδ] at hj
      simp only [Pi.sub_apply, Pi.zero_apply] at hj
      exact le_antisymm (hpd.2.1 j) (by omega)
    have hδw : (lead c).2 + δ = w.2 := by
      funext j
      have hj : (lead c).2 j ≤ w.2 j := hpd.2.1 j
      rw [hδ]
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have hwv : (((lead c).1, (lead c).2 + δ) : JVar m n) = w := by
      rw [hδw, hpd.1]
    obtain ⟨g, T, hDC, hg, hT⟩ := deriv_structure c (lead c) hlmax _ δ hδ0 le_rfl
    rw [hwv] at hg hT
    have hvw := rkey_lt_of_isPDeriv hpd
    have hSw : w ∉ (sep c).vars :=
      fun h => absurd (hlmax w (vars_pderiv_subset _ _ h)) (not_le.2 hvw)
    have hTw : degreeOf w T < 1 := by
      rw [degreeOf_eq_zero_of_notMem (fun h => lt_irrefl _ (hT w h))]
      exact one_pos
    obtain ⟨e, Q, r, heq, hdr, hbd⟩ := pseudo_div (sep c) T w 1 hSw hTw p
    have hg' : g = sep c * X w ^ 1 + T := by rw [pow_one]; exact hg
    rw [← hg'] at heq
    refine finish (sep c) g r Q e (hH c hc).2 (hDC.2 x (hCx c hc)) (hDC.1 P hD (hI.sub c hc))
      heq ?_
    intro y hy
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with he | hlt
    · have hyw : w = y := rkey_injective he
      subst hyw
      have := mem_vars_iff_degreeOf_pos.1 hy.1
      omega
    · have hyw : y ≠ w := fun e => (ne_of_gt hlt) (by rw [e])
      have hyS : y ∉ (sep c).vars := fun h =>
        absurd (hlmax y (vars_pderiv_subset _ _ h)) (not_le.2 (hvw.trans hlt))
      have hyT : y ∉ T.vars := fun h => absurd (hT y h) (not_lt.2 hge)
      have hle := hbd y hyw hyS hyT
      obtain ⟨hyr, c', hc', hcase'⟩ := hy
      have hyp : Reducible C y p := ⟨mem_vars_of_degreeOf_le hle hyr, c', hc',
        hcase'.imp id (fun h => ⟨h.1, h.2.trans hle⟩)⟩
      exact absurd (hmax y hyp) (not_le.2 hlt)
  · -- `w` is the leader of `c`, to too high a degree
    subst hwl
    have hdpos : 0 < degreeOf (lead c) c := mem_vars_iff_degreeOf_pos.1 hlc
    have hsplit : c = init c * X (lead c) ^ degreeOf (lead c) c +
        lowPart c (lead c) (degreeOf (lead c) c) :=
      topCoeff_mul_add_lowPart c (lead c) (degreeOf (lead c) c)
    obtain ⟨e, Q, r, heq, hdr, hbd⟩ := pseudo_div (init c)
      (lowPart c (lead c) (degreeOf (lead c) c)) (lead c) (degreeOf (lead c) c)
      (notMem_vars_topCoeff c (lead c)) (degreeOf_lowPart_lt c (lead c) hdpos) p
    rw [← hsplit] at heq
    refine finish (init c) c r Q e (hH c hc).1 (hCx c hc) (hI.sub c hc) heq ?_
    intro y hy
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with he | hlt
    · have hyl : lead c = y := rkey_injective he
      subst hyl
      obtain ⟨-, c', hc', hcase'⟩ := hy
      by_cases hcc : c' = c
      · subst hcc
        rcases hcase' with h | h
        · exact h.2.2 rfl
        · omega
      · obtain ⟨hl, hp'⟩ := hI.pair c' hc' c hc hcc
        rcases hcase' with h | h
        · exact hp' h
        · exact hl h.1.symm
    · have hyw : y ≠ lead c := fun e => (ne_of_gt hlt) (by rw [e])
      have hyI : y ∉ (init c).vars := fun h =>
        absurd (hlmax y (vars_topCoeff_subset _ _ _ h)) (not_le.2 hlt)
      have hyL : y ∉ (lowPart c (lead c) (degreeOf (lead c) c)).vars := fun h =>
        absurd (hlmax y (vars_lowPart_subset _ _ _ h)) (not_le.2 hlt)
      have hle := hbd y hyw hyI hyL
      obtain ⟨hyr, c', hc', hcase'⟩ := hy
      have hyp : Reducible C y p := ⟨mem_vars_of_degreeOf_le hle hyr, c', hc',
        hcase'.imp id (fun h => ⟨h.1, h.2.trans hle⟩)⟩
      exact absurd (hmax y hyp) (not_le.2 hlt)

end CharSet

end RittRaudenbush

open RittRaudenbush in
/-- The characteristic-set property holds over every differential field of characteristic zero,
for at least one differential indeterminate. -/
theorem charSetProperty {m n : ℕ} {U : Type u} [Field U] [CharZero U] [CommDiffRing m U]
    [NeZero n] : CharSetProperty m n U := by
  intro P hP hD
  obtain ⟨N, hN⟩ := exists_stable P hP
  have hI := inv_seqSet P hP N
  refine ⟨seqSet P N, fun c hc => hI.sub c hc, ∏ c ∈ seqSet P N, (init c * sep c), ?_, ?_⟩
  · intro hmem
    obtain ⟨c, hc, hcP⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 hmem
    rcases hP.mem_or_mem hcP with h | h
    exacts [(hI.noinit c hc).1 h, (hI.noinit c hc).2 h]
  · intro x hCx hHx
    have hH : ∀ c ∈ seqSet P N, evalJet (R := U) x (init c) ≠ 0 ∧
        evalJet (R := U) x (sep c) ≠ 0 := by
      intro c hc
      rw [map_prod] at hHx
      have h := Finset.prod_ne_zero_iff.1 hHx c hc
      rw [map_mul] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hstab : ∀ f ∈ P, f ≠ 0 → ∃ c ∈ seqSet P N, ¬ Reduced c f := by
      intro f hf hf0
      by_contra h
      push Not at h
      exact hN ⟨f, hf, hf0, h⟩
    exact reduction P hD hI hstab x hCx hH

end Kolchin
