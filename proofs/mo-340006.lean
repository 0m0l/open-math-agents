import OMAStatements.S_mo_340006

open OMA.S_mo_340006

namespace OMA.Mo340006Proof

lemma pair_card_iff {p : ℕ} (v : ZMod p) (A : Finset (ZMod p)) :
    (pairSums A v).card = A.card ^ 2 ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ c → v * (a - c) ≠ d - b := by
  let f : ZMod p × ZMod p → ZMod p := fun (a, b) => v * a + b
  change ((A ×ˢ A).image f).card = A.card ^ 2 ↔ _
  rw [pow_two, ← Finset.card_product A A, Finset.card_image_iff]
  constructor
  · intro hinj a ha b hb c hc d hd hac he
    have hab : (a, b) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha, hb⟩
    have hcd : (c, d) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hc, hd⟩
    have hf : f (a, b) = f (c, d) := by
      change v * a + b = v * c + d
      linear_combination he
    have hpairs : (a, b) = (c, d) := hinj hab hcd hf
    exact hac (congrArg Prod.fst hpairs)
  · intro h
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    change (a, b) ∈ A ×ˢ A at hab
    change (c, d) ∈ A ×ˢ A at hcd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    change v * a + b = v * c + d at he
    by_cases hac : a = c
    · subst c
      have hbd : b = d := by linear_combination he
      exact Prod.ext rfl hbd
    · have hdiff : v * (a - c) = d - b := by linear_combination he
      exact False.elim (h a ha b hb c hc d hd hac hdiff)

lemma cyclotomic {p : ℕ} [Fact p.Prime] {v : ZMod p}
    (hc : v ^ 3 = 1) (hne : v ≠ 1) : v ^ 2 + v + 1 = 0 := by
  have hf : (v - 1) * (v ^ 2 + v + 1) = 0 := by
    calc
      _ = v ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hc
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)

def delta {m : ℕ} (a b : Fin m) : ℤ :=
  (a.val : ℤ) - (b.val : ℤ)

lemma delta_bounds {k : ℕ} (a b : Fin (k + 1)) :
    -(k : ℤ) ≤ delta a b ∧ delta a b ≤ (k : ℤ) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold delta
  omega

lemma square_bound {x k : ℤ} (hlo : -k ≤ x) (hhi : x ≤ k) :
    x ^ 2 ≤ k ^ 2 := by
  have h₁ : 0 ≤ k - x := sub_nonneg.mpr hhi
  have h₂ : 0 ≤ k + x := by omega
  nlinarith only [mul_nonneg h₁ h₂]

lemma norm_bound {x y k : ℤ} (hx : -k ≤ x ∧ x ≤ k) (hy : -k ≤ y ∧ y ≤ k)
    (hd : -k ≤ x - y ∧ x - y ≤ k) :
    x ^ 2 - x * y + y ^ 2 ≤ k ^ 2 := by
  have hx₂ := square_bound hx.1 hx.2
  have hy₂ := square_bound hy.1 hy.2
  by_cases hxy : x * y ≤ 0
  · nlinarith only [hxy, square_bound hd.1 hd.2]
  · by_cases hx₀ : 0 ≤ x
    · have hy₀ : 0 ≤ y := le_of_not_gt fun h =>
        hxy (mul_nonpos_of_nonneg_of_nonpos hx₀ (le_of_lt h))
      rcases le_total x y with h | h
      · nlinarith only [hy₂, mul_nonneg hx₀ (sub_nonneg.mpr h)]
      · nlinarith only [hx₂, mul_nonneg hy₀ (sub_nonneg.mpr h)]
    · have hx₀' : x ≤ 0 := le_of_lt (lt_of_not_ge hx₀)
      have hy₀ : y ≤ 0 := le_of_not_gt fun h =>
        hxy (mul_nonpos_of_nonpos_of_nonneg hx₀' (le_of_lt h))
      rcases le_total x y with h | h
      · nlinarith only [hx₂, mul_nonpos_of_nonpos_of_nonneg hy₀ (sub_nonneg.mpr h)]
      · nlinarith only [hy₂, mul_nonpos_of_nonpos_of_nonneg hx₀' (sub_nonneg.mpr h)]

lemma same_side_bound {r s k : ℤ} (hr : -k ≤ r ∧ r ≤ k) (hs : -k ≤ s ∧ s ≤ k)
    (h : (if r ≤ 0 then true else false) = (if s ≤ 0 then true else false)) :
    -k ≤ r - s ∧ r - s ≤ k := by
  by_cases hr₀ : r ≤ 0 <;> by_cases hs₀ : s ≤ 0
  · omega
  · rw [if_pos hr₀, if_neg hs₀] at h
    cases h
  · rw [if_neg hr₀, if_pos hs₀] at h
    cases h
  · omega

set_option maxHeartbeats 1000000 in
lemma collision_eq {p m : ℕ} {v : ZMod p}
    (hc : v ^ 3 = 1) (hv : v ^ 2 + v + 1 = 0)
    {a b : Fin m × Fin m} (he : value v a = value v b)
    (hsmall : (delta a.1 b.1) ^ 2 - delta a.1 b.1 * delta a.2 b.2 +
      (delta a.2 b.2) ^ 2 < (p : ℤ)) : a = b := by
  let x := delta a.1 b.1
  let y := delta a.2 b.2
  change x ^ 2 - x * y + y ^ 2 < (p : ℤ) at hsmall
  have hcast : v * (x : ZMod p) + (y : ZMod p) = 0 := by
    dsimp only [x, y, delta]
    push_cast
    unfold value at he
    linear_combination he
  have hdvd : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    calc
      _ = (v * (x : ZMod p) + (y : ZMod p)) *
            (v ^ 2 * (x : ZMod p) + (y : ZMod p)) -
          (v ^ 2 + v + 1) * ((x : ZMod p) * (y : ZMod p)) -
          (v ^ 3 - 1) * (x : ZMod p) ^ 2 := by ring
      _ = 0 := by simp [hcast, hv, hc]
  have hnonneg : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
    nlinarith only [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg hsmall hdvd
  have hx₂ : x ^ 2 = 0 := by
    nlinarith only [hz, sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  have hy₂ : y ^ 2 = 0 := by
    nlinarith only [hz, sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
  rw [pow_two] at hx₂ hy₂
  have hx : delta a.1 b.1 = 0 :=
    (mul_eq_zero.mp hx₂).elim (fun h => h) (fun h => h)
  have hy : delta a.2 b.2 = 0 :=
    (mul_eq_zero.mp hy₂).elim (fun h => h) (fun h => h)
  apply Prod.ext
  · apply Fin.ext
    unfold delta at hx
    omega
  · apply Fin.ext
    unfold delta at hy
    omega

set_option maxHeartbeats 1000000 in
lemma interval_lower {p k : ℕ} {v : ZMod p}
    (hc : v ^ 3 = 1) (hv : v ^ 2 + v + 1 = 0) (hp : (k + 1) ^ 2 < p) :
    (k + 1) ^ 2 ≤ 2 * (intervalSums p (k + 1) v).card := by
  have hp' : ((k : ℤ) + 1) ^ 2 < (p : ℤ) := by exact_mod_cast hp
  have hk₀ : 0 ≤ (k : ℤ) := by omega
  have hk : (k : ℤ) ^ 2 < (p : ℤ) := by nlinarith only [hp', hk₀]
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p × Bool :=
    fun a => (value v a, if delta a.1 a.2 ≤ 0 then true else false)
  have hcard : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).card ≤
      (intervalSums p (k + 1) v ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a _
      change f a ∈ intervalSums p (k + 1) v ×ˢ (Finset.univ : Finset Bool)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      change value v a ∈ Finset.univ.image (value (m := k + 1) v)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · intro a _ b _ he
      have hval : value v a = value v b := congrArg Prod.fst he
      have hside :
          (if delta a.1 a.2 ≤ 0 then true else false) =
            (if delta b.1 b.2 ≤ 0 then true else false) :=
        congrArg Prod.snd he
      have hx := delta_bounds a.1 b.1
      have hy := delta_bounds a.2 b.2
      have heq : delta a.1 b.1 - delta a.2 b.2 = delta a.1 a.2 - delta b.1 b.2 := by
        unfold delta
        ring
      have hd : -(k : ℤ) ≤ delta a.1 b.1 - delta a.2 b.2 ∧
          delta a.1 b.1 - delta a.2 b.2 ≤ (k : ℤ) := by
        rw [heq]
        exact same_side_bound (delta_bounds a.1 a.2) (delta_bounds b.1 b.2) hside
      exact collision_eq hc hv hval (lt_of_le_of_lt (norm_bound hx hy hd) hk)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Finset.card_product, pow_two, Nat.mul_comm] using hcard

lemma interval_exact {p k : ℕ} {v : ZMod p}
    (hc : v ^ 3 = 1) (hv : v ^ 2 + v + 1 = 0) (hp : 3 * k ^ 2 < p) :
    (intervalSums p (k + 1) v).card = (k + 1) ^ 2 := by
  have hp' : 3 * (k : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hp
  have hinj : Function.Injective (value (m := k + 1) v) := by
    intro a b he
    apply collision_eq hc hv he
    have hx := delta_bounds a.1 b.1
    have hy := delta_bounds a.2 b.2
    have hsum := sq_nonneg (delta a.1 b.1 + delta a.2 b.2)
    nlinarith only [hp', square_bound hx.1 hx.2, square_bound hy.1 hy.2, hsum]
  unfold intervalSums
  rw [Finset.card_image_of_injective _ hinj]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]

set_option maxHeartbeats 1000000 in
lemma triple_upper {p : ℕ} {v : ZMod p} (hv : v ^ 2 + v + 1 = 0) (k : ℕ) :
    (tripleSums p (k + 1) v).card ≤ (2 * (k + 1) - 1) ^ 2 := by
  let f : Fin (2 * (k + 1) - 1) × Fin (2 * (k + 1) - 1) → ZMod p :=
    fun b => v * ((b.1.val : ZMod p) - (k : ZMod p)) +
      ((b.2.val : ZMod p) - (k : ZMod p))
  have hs : tripleSums p (k + 1) v ⊆ Finset.univ.image f := by
    intro w hw
    unfold tripleSums at hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    have ha := a.1.isLt
    have hb := a.2.1.isLt
    have hd := a.2.2.isLt
    have h₁ : a.1.val ≤ a.2.1.val + k := by omega
    have h₂ : a.1.val ≤ a.2.2.val + k := by omega
    let b : Fin (2 * (k + 1) - 1) := ⟨a.2.1.val + k - a.1.val, by omega⟩
    let d : Fin (2 * (k + 1) - 1) := ⟨a.2.2.val + k - a.1.val, by omega⟩
    refine Finset.mem_image.mpr ⟨(b, d), Finset.mem_univ _, ?_⟩
    change v * (((a.2.1.val + k - a.1.val : ℕ) : ZMod p) - (k : ZMod p)) +
      (((a.2.2.val + k - a.1.val : ℕ) : ZMod p) - (k : ZMod p)) =
        v ^ 2 * a.1.val + v * a.2.1.val + a.2.2.val
    simp only [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_add]
    linear_combination (-(a.1.val : ZMod p)) * hv
  calc
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hs
    _ ≤ _ := by
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
        (Finset.card_image_le (s := Finset.univ) (f := f))

end OMA.Mo340006Proof

theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p hp v _
  constructor
  · exact OMA.Mo340006Proof.pair_card_iff v
  · intro hc hne m hm hmp
    have hv := OMA.Mo340006Proof.cyclotomic hc hne
    cases m with
    | zero => omega
    | succ k =>
      refine ⟨OMA.Mo340006Proof.interval_lower hc hv hmp, ?_,
        OMA.Mo340006Proof.triple_upper hv k⟩
      intro h
      exact OMA.Mo340006Proof.interval_exact hc hv (by simpa using h)
