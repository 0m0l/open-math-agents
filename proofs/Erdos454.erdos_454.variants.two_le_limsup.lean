import FormalConjectures.ErdosProblems.«454»
import Mathlib.NumberTheory.Chebyshev

/-!
Pomerance's supporting-line argument for the prime number graph (Theorem 2.1),
<https://math.dartmouth.edu/~carlp/PDF/paper19.pdf>.
Shortening of the exact proof originally credited to @Genbox.
-/

open Filter Nat

private lemma E (c : ℕ) : ∀ᶠ n in atTop, c * n ≤ n.nth Nat.Prime := by
  have hp : Tendsto (fun n : ℕ => (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (nth_strictMono infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop (max 1 (c * (Real.log 4 + 1)))] with n hπ hlog
  simp only [Function.comp_apply, floor_natCast, max_le_iff] at *
  have : n ≤ (n.nth Nat.Prime).primeCounting :=
    (primeCounting'_nth_eq n).ge.trans (monotone_primeCounting' (le_succ _))
  rify at *
  grw [this, hπ, ← mul_div_assoc, div_le_iff₀ (by linarith), ← hlog.2]
  ring_nf
  rfl

theorem OMA.solution : type_of% @Erdos454.erdos_454.variants.two_le_limsup := by
  have prime_eq : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext prime_iff.symm
  simp only [prime_eq]
  refine le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_)
  let M := N + 1
  let c := (M + 1).nth Nat.Prime + 1
  let g (n : ℕ) : ℤ := n.nth Nat.Prime - (c : ℤ) * (n - M)
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [E (c + 1)] with n hn
    zify at hn
    dsimp [g]
    nlinarith
  have ex : ∃ n, ∀ j, g n ≤ g j := (cofinite_eq_atTop ▸ hg).exists_forall_le
  classical
  let n := Nat.find ex
  have hmin : ∀ j, g n ≤ g j := Nat.find_spec ex
  have hfirst {j} (hj : j < n) : g n < g j :=
    (hmin j).lt_of_ne fun h => Nat.find_min ex hj fun k => h ▸ hmin k
  have hn : M < n := by
    by_contra! h
    have : g n < 0 := (hmin (M + 1)).trans_lt (by simp [g, c])
    dsimp [g] at this
    nlinarith
  have hn1 : 1 < n := by omega
  refine ⟨n, by omega, ?_⟩
  suffices 2 * n.nth Nat.Prime + 2 ≤ Erdos454.f n by exact_mod_cast (show 2 ≤ Erdos454.f n - 2 * n.nth Nat.Prime by omega)
  simp only [Erdos454.f, if_neg hn1.not_ge, prime_eq]
  have : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1, hn1⟩, one_pos⟩⟩
  refine le_ciInf fun ⟨⟨j, hjn⟩, hj0⟩ => ?_
  change 0 < j at hj0
  have hleft := hfirst (show n - j < n by omega)
  have hright := hmin (n + j)
  dsimp [g] at hleft hright
  rw [Int.natCast_sub (by omega)] at hleft
  have ho {k : ℕ} (hk : 0 < k) : Odd (k.nth Nat.Prime) :=
    (prime_nth_prime k).odd_of_ne_two (by have := add_two_le_nth_prime k; omega)
  obtain ⟨d, hd⟩ := (ho (show 0 < n + j by omega)).add_odd (ho (show 0 < n - j by omega))
  change _ ≤ (n + j).nth Nat.Prime + (n - j).nth Nat.Prime
  have : 2 * n.nth Nat.Prime < (n + j).nth Nat.Prime + (n - j).nth Nat.Prime := by
    zify
    linarith
  omega
