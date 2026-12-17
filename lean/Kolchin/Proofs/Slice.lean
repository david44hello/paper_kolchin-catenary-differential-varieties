-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.SliceRing

/-! Density of the intersection of a principal open with a generic coordinate fiber. -/

public section
open scoped Classical
namespace Kolchin.Fiber
universe u
open MvPolynomial
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]
variable {Z : Set (ks m n U)} {K : Subfield U} {j : Fin n} {c : U}

private theorem eval_jet_base {L : Type u} [Field L] [CommDiffRing m L]
    (f : Coord Z →+* L) (g : U →+* L) (hf : Preserves m f) (p : DiffPoly m n U) :
    evalJetAlong g (n := n) (fun k => f (restrict Z (X (k,0)))) p =
      eval₂Hom g (f ∘ fun w : Fin n × (Fin m → ℕ) => restrict Z (X w)) p := by
  unfold evalJetAlong
  congr 2
  funext w
  exact (map_jet hf w.2 (restrict Z (X (w.1,0)))).symm.trans (congrArg f (coord_jet w.1 w.2))

/-- On equations over the common field of definition the two evaluations coincide. -/
private theorem eval_agree {L : Type u} [Field L] [CommDiffRing m L]
    (f : Coord Z →+* L) (g : U →+* L) (hf : Preserves m f)
    (he : ∀ p : Free m K, f (project Z j K p) = g (specialize m c K p))
    (p : DiffPoly m n U) (h : ∃ q : DiffPoly m n K, MvPolynomial.map K.subtype q = p) :
    evalJetAlong g (n := n) (fun k => f (restrict Z (X (k,0)))) p = f (restrict Z p) := by
  rw [eval_jet_base f g hf]
  obtain ⟨q, rfl⟩ := h
  let r := fun w : Fin n × (Fin m → ℕ) => restrict Z (X w)
  have eq : (eval₂Hom g (f ∘ r)).comp (MvPolynomial.map K.subtype) =
      (f.comp (restrict Z)).comp (MvPolynomial.map K.subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, map_C, eval₂Hom_C]
      have ha := (he (C a)).symm
      rw [project_C, specialize_C] at ha
      exact ha
    · intro I
      simp only [RingHom.comp_apply, map_X, eval₂Hom_X', Function.comp_apply, r]
  exact DFunLike.congr_fun eq q

/-- An independent coordinate cannot be constant on the set. -/
theorem proper_slice (hind : DiffIndepOn Z {j}) (c : U) :
    ¬ Z ⊆ {x : ks m n U | x j = c} := by
  intro h
  let p : DiffPoly m n U := X (j,0) - C c
  have hp : p ∈ supported U {w | w.1 ∈ ({j} : Finset _)} := by
    apply Subalgebra.sub_mem
    · exact X_mem_supported.mpr (Finset.mem_singleton_self _)
    · rw [C_eq_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
  have he := hind p hp fun x hx => by
    change ev x p = 0
    have eq : x j = c := h hx
    simp [p, jet_base, eq]
  have ht := congrArg (eval₂Hom (RingHom.id U) (fun _ : Fin n × (Fin m → ℕ) => c+1)) he
  simp [p] at ht

theorem closed_slice (j : Fin n) (c : U) :
    IsClosed {x : ks m n U | x j = c} := by
  let p : DiffPoly m n U := X (j,0) - C c
  have eq : {x : ks m n U | x j = c}ᶜ = {x : ks m n U | ev x p ≠ 0} := by
    ext x
    simp [p, jet_base, sub_eq_zero]
  exact isOpen_compl_iff.mp (eq.symm ▸ basic_open p)

/-- A principal open meeting the variety also meets a fiber over a free parameter.
One further inequation may have arbitrary ambient coefficients provided that it
holds somewhere in the fiber. -/
theorem slice_meets [CharZero U] (hU : IsDiffClosed m U) (hi : IsIrreducible Z)
    (hind : DiffIndepOn Z {j}) (hK : IsDiffSubfield m K)
    (hc : AlgebraicIndependent K (fun I : Fin m → ℕ => jet I c))
    (E : Finset (DiffPoly m n U)) (hE : ∀ x : ks m n U, x ∈ Z ↔ ∀ p ∈ E, ev x p = 0)
    (o : DiffPoly m n U) (ho : ∃ x ∈ Z, ev x o ≠ 0)
    (hcoef : ∀ p ∈ insert o E, ∃ q : DiffPoly m n K, MvPolynomial.map K.subtype q = p)
    (p : DiffPoly m n U) (hp : p = 1 ∨ ∃ x ∈ Z, x j = c ∧ ev x p ≠ 0) :
    ∃ x ∈ Z, x j = c ∧ ev x o ≠ 0 ∧ ev x p ≠ 0 := by
  classical
  let r := fun w : Fin n × (Fin m → ℕ) => restrict Z (X w)
  have hspecial : p = 1 ∨ ∃ v : Coord Z →+* U, (∀ t : Free m K, v (project Z j K t) =
      specialize m c K t) ∧ eval₂Hom (RingHom.id U) (v ∘ r) p ≠ 0 := by
    rcases hp with h | ⟨x,hx,hxc,hxp⟩
    · exact Or.inl h
    let z : Z := ⟨x,hx⟩
    have hr : value z ∘ r = fun w => jet w.2 (x w.1) := funext fun w => ev_X x w
    exact Or.inr ⟨value z, value_project z hxc, by rw [hr]; exact hxp⟩
  have hne : restrict Z o ≠ 0 := by
    obtain ⟨x,hx,hno⟩ := ho
    intro he
    exact hno ((congrArg (value (Z := Z) ⟨x,hx⟩) he).trans (map_zero _))
  have := coord_domain hi
  obtain ⟨L, fL, dL, f, g, hf, hg, he, hfo, hfp⟩ := amalgam
    (project Z j K) (specialize m c K) (project_inj hind K) (specialize_inj hc)
    (parameter_diff hK Z j c) r p hspecial (restrict Z o) hne
  let := g.toAlgebra
  let a := fun k => f (r (k,0))
  have haj : a j = g c := by
    simpa only [project_X, specialize_X, jet_base] using he (X 0)
  let t : DiffPoly m n U := X (j,0) - C c
  have hsys : ∀ q ∈ insert t E, evalJetAlong g a q = 0 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · unfold t evalJetAlong
      rw [map_sub, eval₂Hom_X', eval₂Hom_C]
      exact sub_eq_zero.mpr ((jet_base (m := m) (a j)).trans haj)
    change evalJetAlong g (fun k => f (restrict Z (X (k,0)))) q = 0
    rw [eval_agree f g hf he q (hcoef q (Finset.mem_insert_of_mem h))]
    have hq0 : restrict Z q = 0 := by
      apply coord_ext
      intro z
      rw [value_restrict, map_zero]
      exact (hE z).mp z.property q h
    rw [hq0, map_zero]
  have hineq : evalJetAlong g a (o*p) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero ((eval_agree f g hf he o (hcoef _ (Finset.mem_insert_self _ _))).trans_ne hfo)
      ((eval_jet_base f g hf p).trans_ne hfp)
  obtain ⟨x,hx,hne'⟩ := hU L hg n (insert t E) (o*p) ⟨a, hsys, hineq⟩
  let z : ks m n U := x
  have ht : ev z t = 0 := hx t (Finset.mem_insert_self _ _)
  have hzj : z j = c := by simpa [t, jet_base, sub_eq_zero] using ht
  change ev z (o*p) ≠ 0 at hne'
  rw [map_mul] at hne'
  exact ⟨z, (hE z).mpr (fun q hq => hx q (Finset.mem_insert_of_mem hq)), hzj,
    left_ne_zero_of_mul hne', right_ne_zero_of_mul hne'⟩

end Kolchin.Fiber
