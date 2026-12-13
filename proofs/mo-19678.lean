import OMAStatements.S_mo_19678

open OMA.S_mo_19678

namespace OMA.P_mo_19678

def E : Subring (ℕ → ℤ) where
  carrier := {f | ∃ N c, ∀ n ≥ N, f n = c}
  zero_mem' := ⟨0, 0, fun _ _ => rfl⟩
  one_mem' := ⟨0, 1, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    refine ⟨max N M, c+d, fun n hn => ?_⟩
    change f n + g n = c+d
    rw [hf n (by omega), hg n (by omega)]
  mul_mem' := by
    rintro f g ⟨N, c, hf⟩ ⟨M, d, hg⟩
    refine ⟨max N M, c*d, fun n hn => ?_⟩
    change f n * g n = c*d
    rw [hf n (by omega), hg n (by omega)]
  neg_mem' := by
    rintro f ⟨N, c, hf⟩
    refine ⟨N, -c, fun n hn => ?_⟩
    change -f n = -c
    rw [hf n hn]

def e (n : ℕ) : E :=
  ⟨fun m => if m = n then 1 else 0,
    ⟨n+1, 0, fun m hm => if_neg (by omega)⟩⟩

lemma e_mul (m n : ℕ) (h : m ≠ n) : e m * e n = 0 := by
  apply Subtype.ext
  funext k
  change (if k = m then (1 : ℤ) else 0) * (if k = n then 1 else 0) = 0
  by_cases hk : k = m
  · simp [hk, h]
  · simp [hk]

def ev (n : ℕ) : E →+* ℤ where
  toFun f := f.val n
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl

def pt (n : ℕ) : PrimeSpectrum E :=
  ⟨RingHom.ker (ev n), RingHom.ker_isPrime (ev n)⟩

lemma pt_mem (n : ℕ) (a : E) : a ∈ (pt n).asIdeal ↔ a.val n = 0 :=
  RingHom.mem_ker

lemma e_not_mem (n : ℕ) : e n ∉ (pt n).asIdeal := by
  rw [pt_mem]
  simp [e]

lemma unique_e (p : PrimeSpectrum E) {m n : ℕ}
    (hm : e m ∉ p.asIdeal) (hn : e n ∉ p.asIdeal) : m = n := by
  by_contra h
  exact (p.isPrime.mem_or_mem_of_mul_eq_zero (e_mul m n h)).elim hm hn

def J : Ideal E := Ideal.span (Set.range e)

lemma in_U (p : PrimeSpectrum E) (n : ℕ) (h : e n ∉ p.asIdeal) : p ∈ U J := by
  intro hj
  exact h (hj (Ideal.subset_span ⟨n, rfl⟩))

end OMA.P_mo_19678

open OMA.P_mo_19678

theorem OMA.solution : type_of% @OMA.S_mo_19678.main := by
  classical
  intro H
  let σ : ∀ p : PrimeSpectrum E, Localization.AtPrime p.asIdeal :=
    fun p => if ∃ n : ℕ, n % 2 = 0 ∧ e n ∉ p.asIdeal then 1 else 0
  have hs (p : PrimeSpectrum E) (n : ℕ) (h : e n ∉ p.asIdeal) :
      σ p = if n % 2 = 0 then 1 else 0 := by
    by_cases hn : n % 2 = 0
    · simp [σ, hn, show ∃ m : ℕ, m % 2 = 0 ∧ e m ∉ p.asIdeal from ⟨n, hn, h⟩]
    · have hno : ¬ ∃ m : ℕ, m % 2 = 0 ∧ e m ∉ p.asIdeal := by
        rintro ⟨m, hm, hm'⟩
        exact hn (unique_e p hm' h ▸ hm)
      simp [σ, hn, hno]
  have hr : IsRegularOn (U J) σ := by
    intro p hp
    have hex : ∃ n, e n ∉ p.asIdeal := by
      by_contra hh
      push_neg at hh
      exact hp (Ideal.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hh n))
    obtain ⟨n, hn⟩ := hex
    refine ⟨PrimeSpectrum.basicOpen (e n), (PrimeSpectrum.basicOpen _).isOpen,
      (PrimeSpectrum.mem_basicOpen _ _).2 hn, ?_, (if n % 2 = 0 then 1 else 0), 1, ?_⟩
    · intro q hq
      exact in_U q n ((PrimeSpectrum.mem_basicOpen _ _).1 hq)
    · intro q hq
      refine ⟨(Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, ?_⟩
      rw [hs q n ((PrimeSpectrum.mem_basicOpen _ _).1 hq)]
      by_cases hh : n % 2 = 0 <;> simp [hh]
  obtain ⟨a, s, hs', ha⟩ := H E J σ hr
  have hU (n : ℕ) : pt n ∈ U J := in_U _ _ (e_not_mem n)
  have hzero (n : ℕ) (hn : n % 2 ≠ 0) : a.val n = 0 := by
    have heq := ha (pt n) (hU n)
    rw [hs (pt n) n (e_not_mem n), if_neg hn, mul_zero] at heq
    apply (pt_mem n a).mp
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (pt n).asIdeal) (pt n).asIdeal a).mp
    rw [← heq]
    exact Ideal.zero_mem _
  have hnonzero (n : ℕ) (hn : n % 2 = 0) : a.val n ≠ 0 := by
    have heq := ha (pt n) (hU n)
    rw [hs (pt n) n (e_not_mem n), if_pos hn, mul_one] at heq
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (pt n).asIdeal) (pt n).asIdeal s).2 (hs' _ (hU n))
    rw [heq] at hu
    intro haz
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (pt n).asIdeal) (pt n).asIdeal a).1 hu ((pt_mem n a).2 haz)
  obtain ⟨N, c, hc⟩ := a.property
  apply hnonzero (2*N) (by omega)
  rw [hc (2*N) (by omega), ← hc (2*N+1) (by omega)]
  exact hzero (2*N+1) (by omega)
