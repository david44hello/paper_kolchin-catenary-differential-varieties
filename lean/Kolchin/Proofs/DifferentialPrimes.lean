-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-! Minimal primes over differential ideals in rational algebras. -/

public section
namespace Kolchin

variable {S : Type*} [CommRing S] {I p : Ideal S}

/-- An element of a minimal prime becomes nilpotent modulo the ideal after localization.
The multiplier keeps the assertion in the original ring. -/
private theorem power_witness (hp : p ∈ I.minimalPrimes) {x : S} (hx : x ∈ p) :
    ∃ n : ℕ, ∃ a ∉ p, x ^ n * a ∈ I := by
  let T : Submonoid S := {
    carrier := {z | ∃ n : ℕ, ∃ a ∉ p, x ^ n * a = z}
    one_mem' := ⟨0, 1, hp.isPrime.one_notMem, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨n, a, ha, rfl⟩ ⟨m, b, hb, rfl⟩
      exact ⟨n+m, a*b, hp.isPrime.mul_notMem ha hb, by rw [pow_add]; ring⟩ }
  by_contra h
  have hd : Disjoint (I : Set S) (T : Set S) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨n, a, ha, rfl⟩
    exact h ⟨n, a, ha, hz⟩
  obtain ⟨q, hq, hIq, hqT⟩ := I.exists_le_prime_disjoint T hd
  have hqp : q ≤ p := by
    intro z hz
    by_contra hzp
    exact Set.disjoint_left.mp hqT hz ⟨0, z, hzp, by simp⟩
  have hxq : x ∈ q := hp.2 ⟨hq, hIq⟩ hqp hx
  exact Set.disjoint_left.mp hqT hxq ⟨1, 1, hp.isPrime.one_notMem, by simp⟩

section Differential
variable [Algebra ℚ S]

/-- Stability under one derivation passes to each minimal prime. The proof works
separately for every derivation in a family, without a commutativity assumption. -/
theorem differential_minimal_prime (D : Derivation ℚ S S)
    (hI : ∀ x ∈ I, D x ∈ I) (hp : p ∈ I.minimalPrimes) :
    ∀ x ∈ p, D x ∈ p := by
  intro x hx
  obtain ⟨n, a, ha, hmul⟩ := power_witness hp hx
  by_contra hn
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hmul
    exact ha (hp.le hmul)
  | succ n ih =>
    have hunit : IsUnit ((n.succ : ℕ) : S) := by
      have hrat : IsUnit (n.succ : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)
      simpa only [map_natCast] using hrat.map (algebraMap ℚ S)
    have hnat : (n.succ : S) ∉ p :=
      fun h => hp.isPrime.one_notMem (p.mem_of_dvd hunit.dvd h)
    have hprod := hp.isPrime.mul_notMem (hp.isPrime.mul_notMem hnat hn)
      (hp.isPrime.mul_notMem ha ha)
    apply ih _ hprod
    have hstep := I.sub_mem (I.mul_mem_left a (hI _ hmul)) (I.mul_mem_left (D a) hmul)
    rw [D.leibniz, D.leibniz_pow, Nat.succ_sub_one, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul] at hstep
    convert hstep using 1
    ring

/-- A derivation preserving the generators of an extended ideal preserves the whole ideal. -/
theorem differential_map {R : Type*} [CommRing R] (f : R →+* S)
    (D : Derivation ℚ S S) (J : Ideal R) (h : ∀ x ∈ J, D (f x) ∈ J.map f) :
    ∀ z ∈ J.map f, D z ∈ J.map f := by
  intro z hz
  change z ∈ Submodule.span S (f '' (J : Set R)) at hz
  induction hz using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (J.map f).add_mem hx hy
  | smul a y hy ih =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (J.map f).add_mem ((J.map f).mul_mem_left a ih) ((J.map f).mul_mem_right _ hy)

end Differential

section Lifting

variable {R : Type*} [CommRing R] [Algebra R S] [Algebra.HasGoingDown R S]
variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]

/-- A well-ordered recursion principle for choices that must be below all earlier choices. -/
theorem descending_selection {X : Type*} [PartialOrder X] (base : X)
    (good : ι → X → Prop)
    (step : ∀ (i : ι) (prev : Set.Iio i → X), (∀ j, good j.val (prev j)) →
      Antitone prev → ∃ x, good i x ∧ ∀ j, x ≤ prev j) :
    ∃ f : ι → X, (∀ i, good i (f i)) ∧ Antitone f := by
  classical
  let valid (i : ι) (prev : ∀ j, j < i → X) (x : X) :=
    good i x ∧ ∀ j (h : j < i), x ≤ prev j h
  let pick (i : ι) (prev : ∀ j, j < i → X) :=
    if h : ∃ x, valid i prev x then h.choose else base
  let f := wellFounded_lt.fix (C := fun _ : ι => X) pick
  have ok (i : ι) : good i (f i) ∧ ∀ j < i, f i ≤ f j := by
    induction i using (wellFounded_lt (α := ι)).induction with
    | h i ih =>
      have hmono : Antitone (fun j : Set.Iio i => f j.val) := by
        intro j k hjk
        rcases hjk.eq_or_lt with h | h
        · exact le_of_eq (congrArg (fun j : Set.Iio i => f j.val) h.symm)
        · exact (ih k k.property).2 j h
      obtain ⟨x, hx, hprev⟩ := step i _ (fun j => (ih j j.property).1) hmono
      have hex : ∃ x, valid i (fun j _ => f j) x :=
        ⟨x, hx, fun j hj => hprev ⟨j, hj⟩⟩
      have heq : f i = pick i (fun j _ => f j) := wellFounded_lt.fix_eq pick i
      change valid i (fun j _ => f j) (f i)
      rw [heq, show pick i (fun j _ => f j) = hex.choose from dite_eq_left hex]
      exact hex.choose_spec
  refine ⟨f, fun i => (ok i).1, ?_⟩
  intro i j h
  rcases h.eq_or_lt with he | hl
  · exact le_of_eq (congrArg f he.symm)
  · exact (ok j).2 i hl

/-- Simultaneous lifting below a prescribed upper prime. At every stage, including
a limit, intersect the earlier primes together with the upper prime. Going down
from that intersection and minimizing gives the next choice, with exact contraction. -/
theorem lift_prime_chain (J : ι → Ideal R) (hJ : ∀ i, (J i).IsPrime)
    (hdesc : StrictAnti J) (Q : Ideal S) (hQ : Q.IsPrime)
    (hbound : ∀ i, J i ≤ Q.under R) :
    ∃ P : ι → Ideal S, StrictAnti P ∧ ∀ i, P i ≤ Q ∧
      P i ∈ ((J i).map (algebraMap R S)).minimalPrimes ∧ (P i).under R = J i := by
  let good (i : ι) (p : Ideal S) :=
    p ≤ Q ∧ p ∈ ((J i).map (algebraMap R S)).minimalPrimes ∧ p.under R = J i
  suffices sel : ∃ P : ι → Ideal S, (∀ i, good i (P i)) ∧ Antitone P by
    obtain ⟨P, hP, hanti⟩ := sel
    refine ⟨P, ?_, hP⟩
    intro i j hij
    refine lt_of_le_of_ne (hanti hij.le) ?_
    intro he
    exact (hdesc hij).ne ((hP j).2.2.symm.trans
      ((congrArg (Ideal.under R) he).trans (hP i).2.2))
  apply descending_selection Q good
  intro i prev hprev hanti
  let C := insert Q (Set.range prev)
  have hc : IsChain (· ≤ ·) C := by
    rintro p (rfl | ⟨j, rfl⟩) q (rfl | ⟨k, rfl⟩) _
    · exact Or.inl le_rfl
    · exact Or.inr (hprev k).1
    · exact Or.inl (hprev j).1
    · exact (le_total j k).imp (fun h => hanti h) (fun h => hanti h) |>.symm
  have hC : (sInf C).IsPrime := by
    apply Ideal.sInf_isPrime_of_isChain ⟨Q, Set.mem_insert _ _⟩ hc
    rintro p (rfl | ⟨j, rfl⟩)
    · exact hQ
    · exact (hprev j).2.1.isPrime
  have hle : J i ≤ (sInf C).under R := by
    apply Ideal.map_le_iff_le_comap.mp
    apply le_sInf
    rintro p (rfl | ⟨j, rfl⟩)
    · exact Ideal.map_le_iff_le_comap.mpr (hbound i)
    · exact Ideal.map_le_iff_le_comap.mpr ((hdesc j.property).le.trans_eq (hprev j).2.2.symm)
  have := hJ i
  have : (sInf C).LiesOver ((sInf C).under R) := ⟨rfl⟩
  obtain ⟨p, hpc, hp, hover⟩ := Ideal.exists_ideal_le_liesOver_of_le (sInf C) hle
  have he : J i = p.under R := p.over_def _
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mpr he.le)
  have hqc := hqp.trans hpc
  refine ⟨q, ⟨hqc.trans (sInf_le (Set.mem_insert _ _)), hq, ?_⟩,
    fun j => hqc.trans (sInf_le (Set.mem_insert_of_mem _ ⟨j, rfl⟩))⟩
  exact le_antisymm ((Ideal.comap_mono hqp).trans he.ge) (Ideal.map_le_iff_le_comap.mp hq.le)

omit [Algebra.HasGoingDown R S] in
/-- A strictly descending well-ordered family of differential primes lifts simultaneously
through a flat differential algebra. Every lift is minimal over the extended ideal,
contracts exactly, and lies inside the prescribed prime. -/
theorem lift_differential_chain [Module.Flat R S] [Algebra ℚ R] [Algebra ℚ S]
    {κ : Type*} (d : κ → Derivation ℚ R R) (D : κ → Derivation ℚ S S)
    (hcomm : ∀ j x, D j (algebraMap R S x) = algebraMap R S (d j x))
    (J : ι → Ideal R) (hJ : ∀ i, (J i).IsPrime) (hdesc : StrictAnti J)
    (hd : ∀ i j x, x ∈ J i → d j x ∈ J i)
    (Q : Ideal S) (hQ : Q.IsPrime) (hbound : ∀ i, J i ≤ Q.under R) :
    ∃ P : ι → Ideal S, StrictAnti P ∧ ∀ i, P i ≤ Q ∧
      P i ∈ ((J i).map (algebraMap R S)).minimalPrimes ∧ (P i).under R = J i ∧
      (P i).IsPrime ∧ ∀ j x, x ∈ P i → D j x ∈ P i := by
  obtain ⟨P, hP, h⟩ := lift_prime_chain J hJ hdesc Q hQ hbound
  refine ⟨P, hP, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2, (h i).2.1.isPrime, ?_⟩⟩
  intro j
  apply differential_minimal_prime (D j) _ (h i).2.1
  apply differential_map
  intro x hx
  rw [hcomm]
  exact Ideal.mem_map_of_mem _ (hd i j _ hx)

end Lifting

end Kolchin
