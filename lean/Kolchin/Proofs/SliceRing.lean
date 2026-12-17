-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Kolchin.Proofs.Amalgam
public import Kolchin.Proofs.Parameters

/-! Two realizations of the free jet ring, by a coordinate and by a parameter. -/

@[expose] public section
noncomputable section
namespace Kolchin.Fiber
open CommDiffRing MvPolynomial
universe u
variable {m n : ℕ} {U : Type u} [Field U] [CommDiffRing m U]

theorem map_jet {R S : Type*} [CommRing R] [CommRing S] [CommDiffRing m R] [CommDiffRing m S]
    {f : R →+* S} (hf : Preserves m f) (I : Fin m → ℕ) (x : R) :
    f (jet I x) = jet I (f x) := by
  unfold jet
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have hc : Function.Semiconj f (der (m := m) i) (der (m := m) i) := fun a => (hf i a).symm
    rw [List.foldr_cons, List.foldr_cons, hc.iterate_right (I i) _, ih]

abbrev Free (m : ℕ) (K : Subfield U) := MvPolynomial (Fin m → ℕ) K

def project (Z : Set (ks m n U)) (j : Fin n) (K : Subfield U) : Free m K →+* Coord Z :=
  (restrict Z).comp ((rename (fun I => (j,I))).toRingHom.comp (MvPolynomial.map K.subtype))

def specialize (m : ℕ) [CommDiffRing m U] (c : U) (K : Subfield U) : Free m K →+* U :=
  eval₂Hom K.subtype (fun I => jet I c)

variable {Z : Set (ks m n U)} {K : Subfield U} {j : Fin n} {c : U}

theorem project_inj (hind : DiffIndepOn Z {j}) (K : Subfield U) :
    Function.Injective (project Z j K) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p he
  let q := MvPolynomial.map K.subtype p
  let k : (Fin m → ℕ) → Fin n × (Fin m → ℕ) := fun I => (j,I)
  have hq : rename k q = 0 := by
    apply hind
    · rw [mem_supported]
      intro w hw
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp (vars_rename k q hw)
      exact Finset.mem_singleton_self _
    · intro x hx
      exact (congrArg (value (Z := Z) ⟨x,hx⟩) he).trans (map_zero _)
  have inj : Function.Injective k := fun _ _ h => congrArg Prod.snd h
  apply MvPolynomial.map_injective K.subtype Subtype.val_injective
  apply rename_injective k inj
  rw [map_zero, map_zero]
  exact hq

theorem specialize_inj (hc : AlgebraicIndependent K (fun I : Fin m → ℕ => jet I c)) :
    Function.Injective (specialize m c K) :=
  algebraicIndependent_iff_injective_aeval.mp hc

@[simp] theorem project_C (a : K) :
    project Z j K (C a) = restrict Z (C (a : U)) := by simp [project]
@[simp] theorem project_X (I : Fin m → ℕ) :
    project Z j K (X I) = restrict Z (X (j,I)) := by simp [project]
@[simp] theorem specialize_C (a : K) :
    specialize m c K (C a) = (a : U) := by simp [specialize]
@[simp] theorem specialize_X (I : Fin m → ℕ) :
    specialize m c K (X I) = jet I c := by simp [specialize]

theorem value_project (z : Z) (hz : z.val j = c) (p : Free m K) :
    value z (project Z j K p) = specialize m c K p := by
  have eq : (value z).comp (project Z j K) = specialize m c K := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro I; simp [hz]
  exact DFunLike.congr_fun eq p

theorem parameter_diff (hK : IsDiffSubfield m K) (Z : Set (ks m n U)) (j : Fin n)
    (c : U) (i : Fin m) (p : Free m K) :
    ∃ q : Free m K, project Z j K q = der (m := m) i (project Z j K p) ∧
      specialize m c K q = der (m := m) i (specialize m c K p) := by
  have hx (I : Fin m → ℕ) :
      ∃ q : Free m K, project Z j K q = der (m := m) i (project Z j K (X I)) ∧
        specialize m c K q = der (m := m) i (specialize m c K (X I)) := by
    refine ⟨X (Function.update I i (I i + 1)), coord_ext (fun z => ?_), ?_⟩ <;> simp [der_jet]
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C ⟨der (m := m) i a.val, hK i _ a.property⟩, coord_ext (fun z => ?_), ?_⟩ <;> simp
  | add a b ha hb =>
    obtain ⟨p, hp, hp'⟩ := ha
    obtain ⟨q, hq, hq'⟩ := hb
    exact ⟨p + q, by rw [map_add, hp, hq, map_add, map_add],
      by rw [map_add, hp', hq', map_add, map_add]⟩
  | mul_X p I hp =>
    obtain ⟨q, hq, hq'⟩ := hp
    obtain ⟨r, hr, hr'⟩ := hx I
    refine ⟨p * r + X I * q, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, hr, hq, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    · rw [map_add, map_mul, map_mul, hr', hq', map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- Jets of the coordinate functions are the restricted jet variables. -/
theorem coord_jet (j : Fin n) (I : Fin m → ℕ) :
    jet I (restrict Z (X (j,0))) = restrict Z (X (j,I)) := by
  apply coord_ext
  intro z
  have hv : Preserves m (value z) := fun i a => (value_der z a i).symm
  rw [map_jet hv, value_restrict, ev_X, value_restrict, ev_X, jet_base]

end Kolchin.Fiber
