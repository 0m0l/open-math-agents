import OMAReductions.R_oeis_a228730_R1

/-! Reflection across sufficiently large palindromes preserves omitted finite sets. -/

-- Credit: @Suaffeng

namespace OMA.A228730Reflection

open OMA.S_oeis_a228730

private def Omitted (x : ℕ) : Prop := ¬ ∃ i : ℕ, a i = x

private theorem mem_prefix {n m : ℕ} : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [a, pre, eq_comm]
  | succ n ih =>
    have h : pre (n + 1) = pre n ++ [a (n + 1)] := by simp [a, pre]
    rw [h, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_ne i (n + 1) with rfl | hn
      · exact Or.inr rfl
      · exact Or.inl ⟨i, by omega, rfl⟩

private theorem successor (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
  simp [a, pre]

private theorem injective (unbounded : ∀ B : ℕ, ∃ P > B, IsPal P) :
    Function.Injective a := by
  have different {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨P, hP, hp⟩ := unbounded (a j + (pre j).sum)
    let m := P - a j
    have hm : m ∉ pre j := by
      intro hm
      have member_le_sum (l : List ℕ) (hl : m ∈ l) : m ≤ l.sum := by
        induction l with
        | nil => simp at hl
        | cons a l ih =>
          rcases List.mem_cons.mp hl with rfl | hin
          · simp
          · have := ih hin
            simp only [List.sum_cons]
            omega
      have hsum := member_le_sum (pre j) hm
      dsimp [m] at hsum
      omega
    have hpal : IsPal (a j + m) := by
      have hsum : a j + m = P := by dsimp [m]; omega
      rwa [hsum]
    have hnext := Nat.sInf_mem (s := {v : ℕ | v ∉ pre j ∧ IsPal (a j + v)})
      ⟨m, hm, hpal⟩
    rw [← successor] at hnext
    intro heq
    apply hnext.1
    exact mem_prefix.mpr ⟨i, by omega, heq⟩
  intro i j h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact different hij h
  · exact different hji h.symm

private theorem distant_reflection (inj : Function.Injective a) {x : ℕ} (hx : Omitted x) :
    ∃ B, ∀ P ≥ B, IsPal P → x ≤ P ∧ Omitted (P - x) := by
  let indices := (fun n : ℕ => a (n + 1)) ⁻¹' Set.Iic x
  have next_injective : Function.Injective (fun n : ℕ => a (n + 1)) :=
    fun _ _ h => Nat.add_right_cancel (inj h)
  have hidx : indices.Finite := (Set.finite_Iic x).preimage next_injective.injOn
  obtain ⟨b, hb⟩ := (hidx.image a).bddAbove
  refine ⟨x + b + 1, fun P hP hp => ⟨by omega, ?_⟩⟩
  rintro ⟨n, hn⟩
  have hpal : IsPal (a n + x) := by
    have heq : a n + x = P := by omega
    rwa [heq]
  have hxpre : x ∉ pre n := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_prefix.mp h
    exact hx ⟨i, hi⟩
  have hnext : a (n + 1) ≤ x := by
    rw [successor]
    exact Nat.sInf_le ⟨hxpre, hpal⟩
  have hle : a n ≤ b := hb ⟨n, hnext, rfl⟩
  omega

private theorem reflect_finset (inj : Function.Injective a) (F : Finset ℕ)
    (hF : ∀ x ∈ F, Omitted x) :
    ∃ B, ∀ P ≥ B, IsPal P → ∀ x ∈ F, x ≤ P ∧ Omitted (P - x) := by
  classical
  have hreflect (x : ℕ) : ∃ B, ∀ P ≥ B, IsPal P → Omitted x →
      x ≤ P ∧ Omitted (P - x) := by
    by_cases hx : Omitted x
    · obtain ⟨B, hB⟩ := distant_reflection inj hx
      exact ⟨B, fun P hP hp _ => hB P hP hp⟩
    · exact ⟨0, fun _ _ _ hm => (hx hm).elim⟩
  choose bound hbound using hreflect
  exact ⟨F.sup bound, fun P hP hp x hx =>
    hbound x P ((Finset.le_sup (f := bound) hx).trans hP) hp (hF x hx)⟩

theorem omitted_shift_of_palindromes
    (pairs : ∀ d : ℕ, d = 2 ∨ d = 11 → ∀ B : ℕ, ∃ P > B, IsPal P ∧ IsPal (P + d)) :
    OMA.R_oeis_a228730_R1.H1 := by
  intro d hd F hF B
  have unbounded (b : ℕ) : ∃ P > b, IsPal P := by
    obtain ⟨P, hP, hpal, _⟩ := pairs 2 (Or.inl rfl) b
    exact ⟨P, hP, hpal⟩
  have inj := injective unbounded
  obtain ⟨threshold, hthreshold⟩ := reflect_finset inj F hF
  obtain ⟨P, hP, hPalP⟩ := unbounded threshold
  let reflected := F.image (P - ·)
  have href : ∀ y ∈ reflected, Omitted y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hthreshold P hP.le hPalP x hx).2
  obtain ⟨bound, hbound⟩ := reflect_finset inj reflected href
  obtain ⟨Q, hQ, hPalQ, hPalQd⟩ := pairs d hd (max bound (B + P))
  refine ⟨Q - P, by omega, fun x hx => ?_⟩
  have hxP := (hthreshold P hP.le hPalP x hx).1
  have hy : P - x ∈ reflected := Finset.mem_image_of_mem _ hx
  have first := (hbound Q (by omega) hPalQ (P - x) hy).2
  have second := (hbound (Q + d) (by omega) hPalQd (P - x) hy).2
  have hfirst : Q - (P - x) = Q - P + x := by omega
  have hsecond : Q + d - (P - x) = Q - P + x + d := by omega
  exact ⟨hfirst ▸ first, hsecond ▸ second⟩

end OMA.A228730Reflection

namespace PalPairs

private theorem nines_value (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private theorem nines_pal (k : ℕ) :
    (Nat.digits 10 (Nat.ofDigits 10 (List.replicate (k + 1) 9))).reverse =
      Nat.digits 10 (Nat.ofDigits 10 (List.replicate (k + 1) 9)) := by
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp
  · intro l hl
    have e : l = 9 := (List.mem_replicate.mp hl).2
    omega
  · intro h
    have e := (List.mem_replicate.mp (List.getLast_mem h)).2
    omega

private theorem wrapped_pal {a c : ℕ} (ha : a < 10) (ha0 : a ≠ 0) (hc : c < 10) (k : ℕ) :
    (Nat.digits 10 (Nat.ofDigits 10 (a :: (List.replicate k c ++ [a])))).reverse =
      Nat.digits 10 (Nat.ofDigits 10 (a :: (List.replicate k c ++ [a]))) := by
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp [List.reverse_cons, List.reverse_append]
  · intro l hl
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl
    · exact ha
    · simpa only [(List.mem_replicate.mp hl).2] using hc
    · exact ha
  · intro h
    rw [List.getLast_cons (by simp), List.getLast_concat]
    exact ha0

private theorem wrapped_value (a c k : ℕ) :
    Nat.ofDigits 10 (a :: (List.replicate k c ++ [a])) =
      a + 10 * (Nat.ofDigits 10 (List.replicate k c) + 10 ^ k * a) := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton]

theorem arbitrarily_large_pal_pairs (d : ℕ) (hd : d = 2 ∨ d = 11) (B : ℕ) :
    ∃ P > B, (Nat.digits 10 P).reverse = Nat.digits 10 P ∧
      (Nat.digits 10 (P + d)).reverse = Nat.digits 10 (P + d) := by
  let k := Nat.log 10 (B + 10)
  have hk : B + 10 < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rcases hd with rfl | rfl
  · let P := Nat.ofDigits 10 (List.replicate (k + 1) 9)
    have hp : P + 1 = 10 ^ (k + 1) := nines_value (k + 1)
    have he : P + 2 = Nat.ofDigits 10 (1 :: (List.replicate k 0 ++ [1])) := by
      rw [wrapped_value, Nat.ofDigits_replicate_zero, pow_succ] at *
      omega
    refine ⟨P, by omega, nines_pal k, ?_⟩
    rw [he]
    exact wrapped_pal (by decide) (by decide) (by decide) k
  · let P := Nat.ofDigits 10 (1 :: (List.replicate k 9 ++ [1]))
    have hp : P = 1 + 10 * (Nat.ofDigits 10 (List.replicate k 9) + 10 ^ k) := by
      simpa only [Nat.mul_one] using wrapped_value 1 9 k
    have hn := nines_value k
    have he : P + 11 = Nat.ofDigits 10 (2 :: (List.replicate k 0 ++ [2])) := by
      rw [wrapped_value, Nat.ofDigits_replicate_zero]
      omega
    have hP : B < P := by
      rw [pow_succ] at hk
      omega
    refine ⟨P, hP, wrapped_pal (by decide) (by decide) (by decide) k, ?_⟩
    rw [he]
    exact wrapped_pal (by decide) (by decide) (by decide) k

end PalPairs

theorem OMA.solution : OMA.R_oeis_a228730_R1.H1 :=
  OMA.A228730Reflection.omitted_shift_of_palindromes (by
    simpa [OMA.S_oeis_a228730.IsPal] using PalPairs.arbitrarily_large_pal_pairs)
