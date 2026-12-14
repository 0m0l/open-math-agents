import OMAStatements.S_mse_447334
import Mathlib

namespace OMA.Aux447334

/-- A prime attached to each cell `(i, j)`, distinct cells getting distinct primes. -/
noncomputable def q (c : ℕ × ℕ) : ℕ := Nat.nth Nat.Prime (Nat.pair c.1 c.2)

lemma q_prime (c : ℕ × ℕ) : (q c).Prime := Nat.prime_nth_prime _

lemma q_inj : Function.Injective q := by
  intro c c' h
  have h' := (Nat.nth_injective Nat.infinite_setOfPred_prime) h
  rcases Nat.pair_eq_pair.mp h' with ⟨h1, h2⟩
  exact Prod.ext h1 h2

lemma q_coprime {c c' : ℕ × ℕ} (h : c ≠ c') : Nat.Coprime (q c) (q c') :=
  (Nat.coprime_primes (q_prime c) (q_prime c')).mpr (fun e => h (q_inj e))

lemma crt (a : ℕ × ℕ → ℕ) (t : Finset (ℕ × ℕ)) : ∃ k : ℕ, ∀ c ∈ t, k ≡ a c [MOD q c] := by
  have r := Nat.chineseRemainderOfFinset a q t (fun c _ => (q_prime c).ne_zero)
    (fun c _ c' _ h => q_coprime h)
  exact ⟨r.1, r.2⟩

lemma dvd_of_modEq_sub {m r p x : ℕ} (hx : p + r = x) (h : x ≡ r [MOD m]) : m ∣ p := by
  have h2 : p + r ≡ 0 + r [MOD m] := by
    rw [hx, zero_add]
    exact h
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' r h2)

end OMA.Aux447334

open OMA.S_mse_447334 OMA.Aux447334 in
theorem OMA.solution : type_of% @OMA.S_mse_447334.main := by
  intro C N
  classical
  obtain ⟨k, hk⟩ := crt (fun c => c.1) (Finset.range (C + 1) ×ˢ Finset.range (C + 1))
  obtain ⟨k', hk'⟩ := crt (fun c => c.2) (Finset.range (C + 1) ×ˢ Finset.range (C + 1))
  have hQpos : 0 < ∏ c ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1), q c :=
    Finset.prod_pos (fun c _ => (q_prime c).pos)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ∏ c ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1), q c := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact hQpos
  have hdvd : ∀ c ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1), q c ∣ Q := by
    intro c hc
    rw [hQ]
    exact Finset.dvd_prod_of_mem q hc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = k + (N + C + 1) * Q := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = k' + n * Q := ⟨_, rfl⟩
  have hnge : N + C + 1 ≤ n := by
    have : N + C + 1 ≤ (N + C + 1) * Q := Nat.le_mul_of_pos_right _ hQ1
    omega
  have hn'ge : n ≤ n' := by
    have : n ≤ n * Q := Nat.le_mul_of_pos_right _ hQ1
    omega
  have hmod : ∀ c ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1), n ≡ c.1 [MOD q c] := by
    intro c hc
    have h0 : (N + C + 1) * Q ≡ 0 [MOD q c] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left (hdvd c hc) _)
    have h1 : k + (N + C + 1) * Q ≡ c.1 + 0 [MOD q c] := Nat.ModEq.add (hk c hc) h0
    rw [hn]
    simpa using h1
  have hmod' : ∀ c ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1), n' ≡ c.2 [MOD q c] := by
    intro c hc
    have h0 : n * Q ≡ 0 [MOD q c] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_left (hdvd c hc) _)
    have h1 : k' + n * Q ≡ c.2 + 0 [MOD q c] := Nat.ModEq.add (hk' c hc) h0
    rw [hn']
    simpa using h1
  refine ⟨n, by omega, ?_⟩
  have hgood : Good n n := by
    intro m hm
    exact ⟨1, m, one_pos, by omega, by omega, by omega, by omega, le_refl m,
      Nat.coprime_one_left m⟩
  have hbad : ∀ e : ℕ, e ≤ C → ¬ Good n e := by
    intro e he hG
    obtain ⟨p, p', hp, hp', h1, h2, h3, h4, hcop⟩ := hG n' hn'ge
    have hc : (n - p, n' - p') ∈ Finset.range (C + 1) ×ˢ Finset.range (C + 1) := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor <;> omega
    have hdp : q (n - p, n' - p') ∣ p :=
      dvd_of_modEq_sub (by omega) (hmod _ hc)
    have hdp' : q (n - p, n' - p') ∣ p' :=
      dvd_of_modEq_sub (by omega) (hmod' _ hc)
    have hg : q (n - p, n' - p') ∣ Nat.gcd p p' := Nat.dvd_gcd hdp hdp'
    rw [Nat.Coprime] at hcop
    rw [hcop] at hg
    exact (q_prime (n - p, n' - p')).one_lt.ne' (Nat.dvd_one.mp hg)
  have hmem : sInf {e : ℕ | Good n e} ∈ {e : ℕ | Good n e} := Nat.sInf_mem ⟨n, hgood⟩
  show C < sInf {e : ℕ | Good n e}
  by_contra hcon
  exact hbad _ (not_lt.mp hcon) hmem
