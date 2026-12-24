import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1
import Mathlib

namespace A307792Suffix

private def words : ℕ → Finset (List ℕ) :=
  Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ S => (({1,3,7,9} : Finset ℕ) ×ˢ S).image (fun p => p.1 :: p.2))

private theorem mem_words (k : ℕ) (w : List ℕ) (hlen : w.length = k)
    (hs : ∀ d ∈ w, d ∈ ({1,3,7,9} : Finset ℕ)) : w ∈ words k := by
  induction k generalizing w with
  | zero =>
    change w ∈ ({[]} : Finset (List ℕ))
    exact Finset.mem_singleton.mpr (List.eq_nil_of_length_eq_zero hlen)
  | succ k ih =>
    cases w with
    | nil => simp at hlen
    | cons d w =>
      change d :: w ∈ (({1,3,7,9} : Finset ℕ) ×ˢ words k).image (fun p => p.1 :: p.2)
      refine Finset.mem_image.mpr ⟨(d, w), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hs d (by simp)
      · exact ih w (by simpa using hlen) (fun z hz => hs z (List.mem_cons_of_mem _ hz))

end A307792Suffix

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H3 := by
  intro k n t ht hn h5 hs hp
  have hdt := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < t)
  rw [ht] at hdt
  let w := (Nat.digits 10 (t / 10)).take k
  have htake : (Nat.digits 10 t).take (k + 1) = 1 :: w := by rw [hdt]; rfl
  refine ⟨w, A307792Suffix.mem_words k w ?_ ?_, ?_, ?_⟩
  · have hk := (Nat.lt_digits_length_iff (by decide : 1 < 10) t).mpr hs
    rw [hdt, List.length_cons] at hk
    unfold w
    rw [List.length_take]
    omega
  · intro d hd
    have hu : d ∈ Nat.digits 10 t := by
      rw [hdt]
      exact List.mem_cons_of_mem _ (List.mem_of_mem_take hd)
    have hd10 := Nat.digits_lt_base (by decide : 1 < 10) hu
    have hdvd : d ∣ n := by rw [← hp]; exact List.dvd_prod hu
    have h2d : ¬ 2 ∣ d := fun h => (by omega : ¬ 2 ∣ n) (h.trans hdvd)
    have h5d : ¬ 5 ∣ d := fun h => h5 (h.trans hdvd)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [Nat.self_mod_pow_eq_ofDigits_take (k + 1) t (by decide : 2 ≤ 10), htake]
  · have he := congrArg List.prod (List.take_append_drop (k + 1) (Nat.digits 10 t))
    rw [htake, List.prod_append, List.prod_cons, one_mul, hp] at he
    exact he
