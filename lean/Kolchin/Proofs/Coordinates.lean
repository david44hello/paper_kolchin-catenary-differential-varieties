-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic

/-! Differential polynomial functions on a Kolchin closed set. -/

@[expose] public section
noncomputable section
namespace Kolchin.Fiber
open CommDiffRing MvPolynomial TopologicalSpace
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

theorem jet_base {R : Type*} [CommRing R] [CommDiffRing m R] (a : R) :
    jet (m := m) 0 a = a := by
  unfold jet
  induction List.finRange m with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Differentiation increments the corresponding index and leaves all others unchanged. -/
theorem der_jet {U : Type u} [CommRing U] [CommDiffRing m U] (i : Fin m) (I : Fin m → ℕ) (x : U) :
    der (m := m) i (jet I x) = jet (Function.update I i (I i+1)) x := by
  let D := der (m := m) (R := U)
  let go (J : Fin m → ℕ) := fun l : List (Fin m) => l.foldr (fun k a => (D k)^[J k] a) x
  let J := Function.update I i (I i+1)
  suffices h : ∀ l : List (Fin m), l.Nodup →
      go J l = if i ∈ l then D i (go I l) else go I l by
    exact ((h _ (List.nodup_finRange _)).trans (ite_eq_left (List.mem_finRange i))).symm
  intro l hl
  induction l with
  | nil => simp [go]
  | cons j l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    change (D j)^[J j] (go J l) = if i ∈ j::l then D i ((D j)^[I j] (go I l))
      else (D j)^[I j] (go I l)
    rw [ih ht]
    by_cases he : j = i
    · subst j
      simp [J, hn, Function.iterate_succ_apply']
    · have hc : Function.Commute (D i) (D j) := der_comm i j
      rw [show J j = I j from Function.update_of_ne he _ _]
      by_cases hi : i ∈ l
      · simp only [hi, List.mem_cons, or_true, ↓reduceIte]
        exact (hc.iterate_right _ _).symm
      · simp [hi, Ne.symm he]

abbrev ks (m n : ℕ) (U : Type u) := KolchinSpace m n U

def ev (x : ks m n U) : DiffPoly m n U →+* U := evalJet (n := n) (R := U) x

@[simp] theorem ev_X (x : ks m n U) (w : Fin n × (Fin m → ℕ)) :
    ev x (X w) = jet w.2 (x w.1) := eval₂Hom_X' _ _ _
@[simp] theorem ev_C (x : ks m n U) (a : U) : ev x (C a) = a :=
  eval₂Hom_C (RingHom.id U) _ _

theorem basic_open (p : DiffPoly m n U) : IsOpen {x : ks m n U | ev x p ≠ 0} :=
  isOpen_generateFrom_of_mem ⟨p, rfl⟩

/-- Functions obtained by restricting all polynomial expressions in the jets. -/
def onSet (Z : Set (ks m n U)) : DiffPoly m n U →+* (Z → U) :=
  RingHom.pi fun z => ev z.val

abbrev Coord (Z : Set (ks m n U)) := (onSet Z).range

def restrict (Z : Set (ks m n U)) : DiffPoly m n U →+* Coord Z := (onSet Z).rangeRestrict

def value {Z : Set (ks m n U)} (z : Z) : Coord Z →+* U :=
  (Pi.evalRingHom (fun _ : Z => U) z).comp (onSet Z).range.subtype

@[simp] theorem value_restrict {Z : Set (ks m n U)} (z : Z) (p : DiffPoly m n U) :
    value z (restrict Z p) = ev z.val p := rfl

theorem coord_ext {Z : Set (ks m n U)} {a b : Coord Z}
    (he : ∀ z : Z, value z a = value z b) : a = b := Subtype.ext (funext he)

theorem coord_rep {Z : Set (ks m n U)} (a : Coord Z) : ∃ p, restrict Z p = a := by
  obtain ⟨p, hp⟩ := RingHom.mem_range.mp a.property
  exact ⟨p, Subtype.ext hp⟩

theorem coord_domain {Z : Set (ks m n U)} (hi : IsIrreducible Z) :
    IsDomain (Coord Z) := by
  classical
  obtain ⟨z,hz⟩ := hi.1
  have : Nontrivial (Coord Z) :=
    ⟨0, 1, fun h => zero_ne_one (by simpa using congrArg (value (Z := Z) ⟨z,hz⟩) h : (0 : U) = 1)⟩
  have : NoZeroDivisors (Coord Z) := by
    constructor
    intro a b he
    obtain ⟨p, rfl⟩ := coord_rep a
    obtain ⟨q, rfl⟩ := coord_rep b
    have non (p : DiffPoly m n U) (hp : restrict Z p ≠ 0) :
        (Z ∩ {z : ks m n U | ev z p ≠ 0}).Nonempty := by
      by_contra h
      apply hp
      apply coord_ext
      intro x
      rw [value_restrict, map_zero]
      exact by_contra fun hne => h ⟨x, x.property, hne⟩
    by_contra! hn
    obtain ⟨x, hxz, hp, hq⟩ := hi.2 _ _ (basic_open p) (basic_open q) (non p hn.1) (non q hn.2)
    have h := congrArg (value (Z := Z) ⟨x,hxz⟩) he
    rw [map_mul, value_restrict, value_restrict, map_zero] at h
    exact mul_ne_zero hp hq h
  exact NoZeroDivisors.to_isDomain _

theorem deriv_mem (Z : Set (ks m n U)) (i : Fin m) (a : Coord Z) :
    (fun z : Z => der (m := m) i (value z a)) ∈ (onSet Z).range := by
  obtain ⟨p, rfl⟩ := coord_rep a
  induction p using MvPolynomial.induction_on with
  | C x =>
    exact ⟨C (der (m := m) i x), funext fun z => by
      change ev z.val _ = der (m := m) i (value z (restrict Z _))
      simp⟩
  | add p q hp hq =>
    convert (onSet Z).range.add_mem hp hq using 1
    ext z
    simp
  | mul_X p w hp =>
    have hv : (fun z : Z => der (m := m) i (value z (restrict Z (X w)))) ∈ (onSet Z).range := by
      refine ⟨X (w.1, Function.update w.2 i (w.2 i + 1)), funext fun z => ?_⟩
      change ev z.val _ = _
      simp [der_jet]
    convert (onSet Z).range.add_mem
      ((onSet Z).range.mul_mem (restrict Z p).property hv)
      ((onSet Z).range.mul_mem (restrict Z (X w)).property hp) using 1
    funext z
    change der (m := m) i (value z _) =
      value z (restrict Z p) * der (m := m) i (value z (restrict Z (X w))) +
      value z (restrict Z (X w)) * der (m := m) i (value z (restrict Z p))
    rw [map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

noncomputable def coordDer (Z : Set (ks m n U)) (i : Fin m) : Derivation ℤ (Coord Z) (Coord Z) where
  toFun a := ⟨_, deriv_mem Z i a⟩
  map_add' a b := coord_ext fun z => by
    change der (m := m) i (value z (a+b)) = _
    rw [map_add, map_add, map_add]; rfl
  map_smul' c a := coord_ext fun z => by
    change der (m := m) i (value z (c • a)) = _
    simp only [RingHom.id_apply, map_zsmul]; rfl
  map_one_eq_zero' := coord_ext fun z => by
    change der (m := m) i (value z 1) = value z 0
    simp
  leibniz' a b := coord_ext fun z => by
    change der (m := m) i (value z (a*b)) = _
    simp only [map_mul, smul_eq_mul, Derivation.leibniz, map_add]; rfl

noncomputable instance coordDiff (Z : Set (ks m n U)) : CommDiffRing m (Coord Z) where
  der := coordDer Z
  der_comm i j a := coord_ext fun z => der_comm i j (value z a)

@[simp] theorem value_der {Z : Set (ks m n U)} (z : Z) (a : Coord Z) (i : Fin m) :
    value z (der (m := m) i a) = der (m := m) i (value z a) := rfl

end Kolchin.Fiber
