-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Defs.Basic
public import Kolchin.Proofs.TailLocus
public import Kolchin.Proofs.LexOrder
public import Kolchin.Proofs.Witness

/-! Ordinal blocks through a prescribed subvariety, from a free rational parameter.
The loci for the zero and final ranks are auxiliary bounds. The constructed
members are the components at strictly interior indices. -/

public section
namespace Kolchin
open Ordinal TopologicalSpace Fiber Block
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

/-- A countable supply of coefficient data suffices for every tail simultaneously. -/
private theorem countable_coefficients {s : Set (DiffPoly m n U)} (hs : s.Countable) :
    ∃ K : Subfield U, IsDiffSubfield m K ∧ (K : Set U).Countable ∧
      ∀ p ∈ s, Over K p := by
  choose t ht using fun p : DiffPoly m n U => coeff_set p
  have hc : (⋃ p ∈ s, t p).Countable := hs.biUnion (fun p _ => (ht p).1.countable)
  obtain ⟨K,hK,hc,h⟩ := countable_diff_field m hc
  exact ⟨K,hK,hc, fun p hp => (ht p).2 K (fun a ha => h (Set.mem_iUnion₂.mpr ⟨p,hp,ha⟩))⟩

private theorem tail_system (m : ℕ) :
    ∃ S : Set.Iic (omega0.{0} ^ m) → Set (Indices m), (∀ β, Up (S β)) ∧ StrictAnti S := by
  classical
  obtain ⟨S,_,hadd,hs,_,_⟩ := jet_tails m
  refine ⟨fun a => S a.val, ?_, fun a b hab => hs a b hab b.property⟩
  intro a I hI i
  have eq : Function.update I i (I i+1) = I + Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [eq]
  exact hadd _ _ hI _

variable [CharZero U]

/-- A single free rational parameter produces the full block of the required
order type. A component contains all preceding components by construction,
and each removed jet separates it from the preceding locus. -/
theorem oneBlockStep_of_freeParameterStep (_hm : 0 < m)
    (hU : IsDiffClosed m U) (hUniv : HasDiffTranscendentals m U)
    (hN : NoetherianSpace (KolchinSpace m n U)) (hF : FreeParameterStep m n U) :
    OneBlockStep m n U := by
  classical
  intro W V hwc hwi hvc hvi hwv hd hmin
  obtain ⟨R,ringR,domR,dR,aR,x,g,J,hR,hcard,hgen,hrat,hind,hspec⟩ :=
    hF W V hwc hwi hvc hvi hwv hd hmin
  obtain ⟨E,hE⟩ := finite_equations hvc
  choose p q hpq using hrat
  let support := (E : Set _) ∪ Set.range p ∪ Set.range q
  have hcount : support.Countable := (E.finite_toSet.countable.union
    (Set.countable_range p)).union (Set.countable_range q)
  obtain ⟨K,hK,hc,hcoef⟩ := countable_coefficients hcount
  obtain ⟨c,ht⟩ := hUniv K hK hc
  let L : Ordinal.{0} := ω ^ m
  obtain ⟨S,hup,hdesc⟩ := tail_system m
  let τ (a : Set.Iic L) : Tail K (S a) g c :=
    Classical.choice (tail_exists hK hR (hup a) g ht)
  let T (a : Set.Iic L) := (τ a).family x
  have hwt (a) : W ⊆ T a := fun w hw => (τ a).includes x w (hspec w hw c)
  have htv (a) : T a ⊆ V := (τ a).within x E hE
    (fun r hr => hcoef r (Or.inl (Or.inl hr))) hgen
  have htmono : Monotone T := by
    intro a b hab
    exact (τ a).nested x (τ b) (hdesc.antitone hab)
  obtain ⟨Y,hym,hy⟩ := choose_pieces T (fun a => (τ a).closed x) htmono hwi hwt
  have hg : AlgebraicIndependent U (fun I : Indices m => jet I g) :=
    hind.comp Sum.inl Sum.inl_injective
  have sep (a b : Set.Iic L) (hab : a < b) : ¬Y b ⊆ T a := by
    obtain ⟨I,hin,hout⟩ := Set.exists_of_ssubset (hdesc hab)
    have hp : Over K (p I) := hcoef _ (Or.inl (Or.inr ⟨I,rfl⟩))
    have hq : Over K (q I) := hcoef _ (Or.inr ⟨I,rfl⟩)
    exact (τ a).separates x (τ b) hU hN hg hin hout hp hq
      (hpq I).1 (hpq I).2 (hy b).1
  have hyt (a) : Y a ⊆ T a := (hy a).1.2.2.1
  let C := fun β => if h : β ≤ L then Y ⟨β,h⟩ else V
  have he (β) (h : β ≤ L) : C β = Y ⟨β,h⟩ := dite_eq_left h
  refine ⟨C, ?_, ?_⟩
  · intro β hpos hl
    let a : Set.Iic L := ⟨β,hl.le⟩
    have hwl : W ⊂ Y a :=
      ⟨(hy a).2, fun h => sep ⟨0,Set.mem_Iic.mpr (show 0 ≤ L from zero_le)⟩ a hpos (h.trans (hwt _))⟩
    have huv : Y a ⊂ V :=
      ⟨(hyt a).trans (htv a), fun h => sep a ⟨L,Set.mem_Iic.mpr le_rfl⟩ hl
        (((hyt _).trans (htv _)).trans (h.trans (hyt a)))⟩
    have hcl := (hy a).1.1
    have hir := (hy a).1.2.1
    have hlt : kdim (Y a) < kdim V := lt_of_le_of_ne (kdim_mono huv.1) (fun h =>
      huv.2 (hmin _ hcl hir hwl.1 huv.1 h).ge)
    have hlow := (τ a).dimension_bound x hU hN (J := J) hind (hy a).1
    rw [he β hl.le]
    exact ⟨hcl,hir, by change kdim (Y a) + 1 = kdim V; omega, hwl,huv⟩
  · intro β γ _ hbg hl
    let a : Set.Iic L := ⟨β, (hbg.trans hl).le⟩
    let b : Set.Iic L := ⟨γ, hl.le⟩
    rw [he β a.property, he γ b.property]
    exact ⟨hym (show a ≤ b from hbg.le), fun h => sep a b hbg (h.trans (hyt a))⟩

end Kolchin
