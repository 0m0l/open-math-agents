import FormalConjectures.ErdosProblems.«770»

/-! From prime orders to finite periodic approximations.
H3 controls only new multiples beyond the truncation. It allows arbitrary
overlap, unlike summability of the reciprocal moduli. Compare the
Davenport–Erdős theorem on the lower density of sets of multiples.
-/
namespace OMA.R_Erdos770_erdos_770_parts_i_R2
open Filter Topology Erdos770

def H1 : Prop :=
  ∀ m n : ℕ, (m : ℕ∞) < h n ↔ m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧
    (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n

def H2 : Prop :=
  ∀ m Q : ℕ, ∃ a : ℝ, Set.HasDensity {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧
    q.Prime ∧ m < q ∧ (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n} a

def H3 : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    let L := fun q : ℕ => (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q))
    let A := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧ L q ∣ n}
    let B := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ L q ∣ n}
    ∀ᶠ N : ℕ in atTop, (A \ B).partialDensity Set.univ N < ε

lemma diff (A B : Set ℕ) (hBA : B ⊆ A) (N : ℕ) :
    (A \ B).partialDensity Set.univ N =
    A.partialDensity Set.univ N - B.partialDensity Set.univ N := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← sub_div]
  have he : (A \ B) ∩ Set.Iio N = (A ∩ Set.Iio N) \ (B ∩ Set.Iio N) := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [he]
  have hh := Set.ncard_sdiff_add_ncard_of_subset
    (show B ∩ Set.Iio N ⊆ A ∩ Set.Iio N from fun _ hn => ⟨hBA hn.1,hn.2⟩)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
  congr 1
  apply eq_sub_of_add_eq
  exact_mod_cast hh

lemma approx (A : Set ℕ) (B : ℕ → Set ℕ) (hs : ∀ Q, B Q ⊆ A)
    (hd : ∀ Q, ∃ a, (B Q).HasDensity a)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ Q, ∀ᶠ N in atTop, (A \ B Q).partialDensity Set.univ N < ε) :
    ∃ a, A.HasDensity a := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨Q,hQ⟩ := ht (ε/4) (by positivity)
  obtain ⟨b,hb⟩ := hd Q
  have hv : ∀ᶠ N in atTop, |A.partialDensity Set.univ N - b| < ε/2 := by
    filter_upwards [hQ, (Metric.tendsto_nhds.mp hb) (ε/4) (by positivity)] with N hN hD
    have h0 : 0 ≤ (A \ B Q).partialDensity Set.univ N := by positivity
    rw [diff A _ (hs Q)] at hN h0
    rw [Real.dist_eq, abs_lt] at hD
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  refine ⟨N, fun i hi j hj => ?_⟩
  have hi' := abs_lt.mp (hN i hi)
  have hj' := abs_lt.mp (hN j hj)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → type_of% @Erdos770.erdos_770.parts.i := by
  intro h1 h2 h3 p hp
  let T (m : ℕ) := {n : ℕ | (m : ℕ∞) < h n}
  have hT (m : ℕ) : ∃ a, (T m).HasDensity a := by
    let L := fun q : ℕ => (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q))
    let A := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧ L q ∣ n}
    let B := fun Q : ℕ => {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ L q ∣ n}
    rw [show T m = A from Set.ext fun n => h1 m n]
    refine approx A B ?_ (h2 m) (h3 m)
    rintro Q n (hn | ⟨q,_,hq⟩)
    · exact Or.inl hn
    · exact Or.inr ⟨q,hq⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨a,ha⟩ := hT m
  obtain ⟨b,hb⟩ := hT (m+1)
  have hs : T (m+1) ⊆ T m := fun n hn =>
    lt_trans (show (m:ℕ∞) < ((m+1:ℕ):ℕ∞) by exact_mod_cast Nat.lt_succ_self m) hn
  have he : {n : ℕ | h n = (m.succ : ℕ∞)} = T m \ T (m+1) := by
    ext n
    simp only [T, Set.mem_sdiff,Set.mem_setOf_eq, not_lt, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [← ENat.natCast_add_one_le_iff]
    exact ⟨fun e => ⟨e.ge,e.le⟩, fun e => le_antisymm e.2 e.1⟩
  refine ⟨a-b,?_⟩
  rw [he]
  unfold Set.HasDensity
  simp_rw [diff _ _ hs]
  exact ha.sub hb
end OMA.R_Erdos770_erdos_770_parts_i_R2
