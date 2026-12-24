import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R1
import Mathlib

-- Credit: @cngilliland
/-!
Compress a minimal-height counterexample by a dilation modulo a prime just
above twice its height. Pigeonholing only on a maximal dissociated family
puts a finite upper bound on the exceptional primes for each fixed k.
Both finite-range assertions remain open.
-/
namespace OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R2

open Finset
variable {I : Type} [Fintype I] {p : ℕ}

-- Failure to extend S by i writes f i as a difference of two sums over S.
private theorem spanning (f : I → ZMod p) :
    ∃ S : Finset I, (∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V) ∧
      ∀ i, ∃ U V : Finset I, U ⊆ S ∧ V ⊆ S ∧
        f i = (∑ j ∈ U, f j) - ∑ j ∈ V, f j := by
  classical
  let good (S : Finset I) := ∀ U V : Finset I, U ⊆ S → V ⊆ S →
    (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V
  let A := univ.filter good
  have hA : A.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun U V hU hV _ =>
      (subset_empty.mp hU).trans (subset_empty.mp hV).symm⟩⟩
  obtain ⟨S, hs, hm⟩ := A.exists_max_image card hA
  have hg := (mem_filter.mp hs).2
  refine ⟨S, hg, fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact ⟨{i}, ∅, singleton_subset_iff.mpr hi, empty_subset _, by simp⟩
  by_contra h
  have bad : ¬ good (insert i S) := by
    intro he
    have := hm _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    rw [card_insert_of_notMem hi] at this
    omega
  unfold good at bad
  push Not at bad
  obtain ⟨U, V, hU, hV, he, hne⟩ := bad
  have er (T : Finset I) (ht : T ⊆ insert i S) : T.erase i ⊆ S := by
    intro j hj
    exact (mem_insert.mp (ht (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
  have h1 := er U hU
  have h2 := er V hV
  by_cases a : i ∈ U <;> by_cases b : i ∈ V
  · rw [← sum_erase_add _ _ a, ← sum_erase_add _ _ b] at he
    have e := hg _ _ h1 h2 (add_right_cancel he)
    exact hne (by rw [← insert_erase a, ← insert_erase b, e])
  · rw [erase_eq_of_notMem b] at h2
    exact h ⟨V, U.erase i, h2, h1,
      eq_sub_iff_add_eq.mpr (by rw [add_comm, sum_erase_add _ _ a, he])⟩
  · rw [erase_eq_of_notMem a] at h1
    exact h ⟨U, V.erase i, h1, h2,
      eq_sub_iff_add_eq.mpr (by rw [add_comm, sum_erase_add _ _ b, he])⟩
  · rw [erase_eq_of_notMem a] at h1
    rw [erase_eq_of_notMem b] at h2
    exact hne (hg U V h1 h2 he)

variable [NeZero p]

-- Two dilates with identical interval indices give small signed representatives.
omit [Fintype I] in
private theorem simultaneous (f : I → ZMod p) (S : Finset I)
    (B : ℕ) (hb : 0 < B) (h : B^S.card < p) :
    ∃ m : ZMod p, m ≠ 0 ∧ ∃ z : I → ℤ,
      (∀ i, (z i : ZMod p) = m * f i) ∧ ∀ i ∈ S, |z i| * B < (p : ℤ) := by
  classical
  have hp : 0 < p := NeZero.pos p
  let r := fun (a : ZMod p) (i : I) => (a * f i).val
  let box := fun (a : ZMod p) (i : S) => r a i * B / p
  have hbox (a : ZMod p) (i : S) : box a i < B := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_comm B p]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hb
  let code := fun (a : ZMod p) (i : S) => (⟨box a i, hbox a i⟩ : Fin B)
  obtain ⟨a, b, hab, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card] using h)
  refine ⟨a-b, sub_ne_zero.mpr hab, fun i => (r a i : ℤ) - r b i, fun i => ?_, ?_⟩
  · simp [r, sub_mul]
  intro i hi
  have eq : r a i * B / p = r b i * B / p :=
    congrArg Fin.val (congrFun hc ⟨i, hi⟩)
  have lim (u : ℕ) : u < (u / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have ha := lim (r a i * B)
  have hb' := lim (r b i * B)
  rw [eq, add_mul, one_mul] at ha
  rw [← eq, add_mul, one_mul] at hb'
  have la := Nat.div_mul_le_self (r a i * B) p
  have lb := Nat.div_mul_le_self (r b i * B) p
  rw [← abs_of_nonneg (Nat.cast_nonneg B : (0:ℤ) ≤ B), ← abs_mul, abs_lt, sub_mul]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  omega

-- Cancel the overlap before bounding. This counts each index at most once.
omit [Fintype I] in
private theorem weight_diff (z : I → ℤ) (B : ℤ) (hB : 0 < B)
    (S U V : Finset I) (hu : U ⊆ S) (hv : V ⊆ S)
    (M : ℤ) (hp : 0 < M) (h : ∀ i ∈ S, |z i| * B < M)
    (d : ℕ) (hd : 0 < d) (hs : S.card ≤ d) :
    |(∑ i ∈ U, z i) - ∑ i ∈ V, z i| * B < d * M := by
  classical
  let w := fun i => (if i ∈ U then z i else 0) - (if i ∈ V then z i else 0)
  have eq : (∑ i ∈ S, w i) = (∑ i ∈ U, z i) - ∑ i ∈ V, z i := by
    unfold w
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter,
      show S.filter (· ∈ U) = U from by ext i; simp; exact fun hi => hu hi,
      show S.filter (· ∈ V) = V from by ext i; simp; exact fun hi => hv hi]
  have hw (i : I) (hi : i ∈ S) : |w i| * B ≤ M - 1 := by
    have hz := h i hi
    have hle : |w i| ≤ |z i| := by
      unfold w
      split_ifs <;> simp [abs_nonneg]
    have hl := (mul_le_mul_of_nonneg_right hle hB.le).trans_lt hz
    omega
  rw [← eq]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs w S) hB.le).trans_lt ?_
  rw [sum_mul]
  have hh := sum_le_card_nsmul S (fun i => |w i| * B) (M-1) hw
  rw [nsmul_eq_mul] at hh
  have hc : (S.card : ℤ) ≤ d := by exact_mod_cast hs
  exact hh.trans_lt ((mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ M-1)).trans_lt
    (mul_lt_mul_of_pos_left (by omega) (by exact_mod_cast hd)))

private theorem contract (f : I → ZMod p) (k : ℕ) (hk : 0 < k)
    (large : (max 1 (k-1) * max 4 k)^(k-1) < p)
    (fail : ¬ ∃ S : Finset I, k ≤ S.card ∧ ∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V) :
    ∃ m : ZMod p, m ≠ 0 ∧ ∀ i, ∃ y : ℤ, (y : ZMod p) = m * f i ∧
      |y| * ((max 4 k : ℕ) : ℤ) < p := by
  classical
  obtain ⟨S, hs, hspan⟩ := spanning f
  have hS : S.card < k := lt_of_not_ge fun h => fail ⟨S, h, hs⟩
  let B := max 1 (k-1) * max 4 k
  have hb : 0 < B := by unfold B; exact Nat.mul_pos (by omega) (by omega)
  have hlt : B^S.card < p :=
    lt_of_le_of_lt (pow_le_pow_right₀ hb (show S.card ≤ k-1 by omega)) large
  obtain ⟨m, hm, z, hz, close⟩ := simultaneous f S B hb hlt
  refine ⟨m, hm, fun i => ?_⟩
  obtain ⟨U, V, hu, hv, hr⟩ := hspan i
  refine ⟨(∑ j ∈ U, z j) - ∑ j ∈ V, z j, ?_, ?_⟩
  · rw [hr, mul_sub, mul_sum, mul_sum]
    push_cast
    simp only [hz]
  have hw := weight_diff z B (by positivity) S U V hu hv p
    (by exact_mod_cast NeZero.pos p) close (max 1 (k-1)) (by omega) (by omega)
  unfold B at hw
  rw [Nat.cast_mul, mul_comm (↑(max 1 (k-1) : ℕ) : ℤ), ← mul_assoc] at hw
  rw [mul_comm (↑(max 1 (k-1) : ℕ) : ℤ) (p : ℤ)] at hw
  exact lt_of_mul_lt_mul_right hw (by positivity)

private theorem same_int {q : ℕ} {x y : ℤ} (he : (x : ZMod q) = (y : ZMod q))
    (hb : |x-y| < (q : ℤ)) : x = y := by
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff y x q).mp he.symm)
  by_contra h
  have hne : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hd' : (q : ℤ) ∣ |x-y| := by
    rcases le_total 0 (x-y) with hxy | hxy
    · rwa [abs_of_nonneg hxy]
    · rwa [abs_of_nonpos hxy, dvd_neg]
  exact (not_lt_of_ge (Int.le_of_dvd hne hd')) hb

-- On exactly k indices a congruence between lifted sums cannot wrap around.
omit [Fintype I] in
private theorem transfer {k : ℕ} (hk : 0 < k) (a b : I → ℤ) (m : ZMod p)
    (hb : ∀ i, (b i : ZMod p) = m * (a i : ZMod p))
    (hsmall : ∀ i, |b i| * ((max 4 k : ℕ) : ℤ) < p)
    (T : Finset I) (ht : k ≤ T.card)
    (good : ∀ U V : Finset I, U ⊆ T → V ⊆ T →
      (∑ i ∈ U, b i) = (∑ i ∈ V, b i) → U = V) :
    ∃ S : Finset I, k ≤ S.card ∧ ∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, a i) = (∑ i ∈ V, a i) → U = V := by
  obtain ⟨S, hS, he⟩ := exists_subset_card_eq ht
  refine ⟨S, he.ge, fun U V hu hv eq => good U V (hu.trans hS) (hv.trans hS) ?_⟩
  have hp : 0 < (p : ℤ) := by exact_mod_cast NeZero.pos p
  apply same_int (q := p)
  · have hm (W : Finset I) : ((∑ i ∈ W, b i : ℤ) : ZMod p) =
        m * ((∑ i ∈ W, a i : ℤ) : ZMod p) := by
      push_cast
      simp only [hb, mul_sum]
    rw [hm, hm, eq]
  · have hw := weight_diff b ((max 4 k : ℕ) : ℤ) (by positivity) S U V hu hv p hp
      (fun i _ => hsmall i) (max 4 k) (by omega) (by omega)
    rw [mul_comm (↑(max 4 k : ℕ) : ℤ) (p : ℤ)] at hw
    exact lt_of_mul_lt_mul_right hw (by positivity)

-- Integer arrays of at most quadratic height in the required number of labels.
def H1 : Prop := ∀ (k : ℕ) (I : Type) [Fintype I] (f : I ↪ ℤ),
    2^k ≤ Fintype.card I → (∀ i, |f i| ≤ (4 : ℤ)^k) →
    ∃ S : Finset I, k ≤ S.card ∧ ∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V

-- Prime cyclic arrays with no dilation into the indicated short interval.
def H2 : Prop := ∀ (k p : ℕ), 0 < k → p.Prime → 2 * 4^k < p →
    p ≤ (max 1 (k-1) * max 4 k)^(k-1) → ∀ (I : Type) [Fintype I] (f : I ↪ ZMod p),
    2^k ≤ Fintype.card I →
    (¬ ∃ m : ZMod p, m ≠ 0 ∧ ∀ i, ∃ y : ℤ, (y : ZMod p) = m * f i ∧
      |y| * ((max 4 k : ℕ) : ℤ) < p) →
    ∃ S : Finset I, k ≤ S.card ∧ ∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, f i) = (∑ i ∈ V, f i) → U = V

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1.H2 := by
  classical
  intro small cyclic k I _ f hcard
  by_cases hk : k = 0
  · exact ⟨∅, by omega, fun U V hU hV _ =>
      (subset_empty.mp hU).trans (subset_empty.mp hV).symm⟩
  have hk' : 0 < k := by omega
  by_contra bad
  let fails (a : I ↪ ℤ) := ¬ ∃ S : Finset I, k ≤ S.card ∧
    ∀ U V : Finset I, U ⊆ S → V ⊆ S →
      (∑ i ∈ U, a i) = (∑ i ∈ V, a i) → U = V
  have ex : ∃ H : ℕ, ∃ a : I ↪ ℤ, (∀ i, |a i| ≤ (H : ℤ)) ∧ fails a := by
    refine ⟨∑ i, (f i).natAbs, f, fun i => ?_, bad⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast single_le_sum (f := fun j => (f j).natAbs) (fun j _ => Nat.zero_le _)
      (mem_univ i)
  let H := Nat.find ex
  obtain ⟨a, ha, fail⟩ := Nat.find_spec ex
  change ∀ i, |a i| ≤ (H : ℤ) at ha
  have high : 4^k < H := by
    by_contra! h
    exact fail (small k I a hcard (fun i => (ha i).trans (by exact_mod_cast h)))
  have pos : 0 < H := (by positivity : 0 < 4^k).trans high
  obtain ⟨p, hp, lo, up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*H) (by positivity)
  let : Fact p.Prime := ⟨hp⟩
  have lower : 2 * 4^k < p := by omega
  have sep : Function.Injective (fun i => (a i : ZMod p)) := by
    intro i j h
    apply a.injective
    exact same_int (q := p) h (by
      have ht : 2 * (H : ℤ) < p := by exact_mod_cast lo
      exact (abs_sub _ _).trans_lt (by linarith [ha i, ha j]))
  let g : I ↪ ZMod p := ⟨_, sep⟩
  have modFail : ¬ ∃ S : Finset I, k ≤ S.card ∧
      ∀ U V : Finset I, U ⊆ S → V ⊆ S →
        (∑ i ∈ U, g i) = (∑ i ∈ V, g i) → U = V := by
    rintro ⟨S, hs, h⟩
    apply fail
    refine ⟨S, hs, fun U V hu hv he => h U V hu hv ?_⟩
    change (∑ i ∈ U, (a i : ZMod p)) = ∑ i ∈ V, (a i : ZMod p)
    simpa only [Int.cast_sum] using congrArg (fun z : ℤ => (z : ZMod p)) he
  have move : ∃ m : ZMod p, m ≠ 0 ∧ ∀ i, ∃ y : ℤ, (y : ZMod p) = m * g i ∧
      |y| * ((max 4 k : ℕ) : ℤ) < p := by
    rcases lt_or_ge ((max 1 (k-1) * max 4 k)^(k-1)) p with big | bounded
    · exact contract g k hk' big modFail
    · exact not_not.mp (fun h => modFail (cyclic k p hk' hp lower bounded I g hcard h))
  obtain ⟨m, hm, hmoves⟩ := move
  choose b hb hnew using hmoves
  have inj : Function.Injective b := by
    intro i j he
    apply g.injective
    apply mul_left_cancel₀ hm
    rw [← hb, ← hb, he]
  let b' : I ↪ ℤ := ⟨b, inj⟩
  have height (i : I) : |b' i| ≤ ((H-1 : ℕ) : ℤ) := by
    change |b i| ≤ _
    have hu : (p : ℤ) ≤ 2 * (2 * (H : ℤ)) := by exact_mod_cast up
    have hk1 : (4 : ℤ) ≤ ((max 4 k : ℕ) : ℤ) := by omega
    have h := hnew i
    nlinarith [abs_nonneg (b i), show ((H-1 : ℕ) : ℤ) = (H : ℤ) - 1 by omega]
  have hn : fails b' := by
    rintro ⟨T, ht, ht'⟩
    exact fail (transfer hk' a b m hb hnew T ht ht')
  have hle : H ≤ H-1 := Nat.find_min' ex ⟨b', height, hn⟩
  omega

end OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R2

