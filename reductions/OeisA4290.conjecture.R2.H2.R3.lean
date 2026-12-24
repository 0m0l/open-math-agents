import OMAReductions.R_OeisA4290_conjecture_R2

-- Reduction OeisA4290.conjecture.R2.H2.R3 of step OeisA4290.conjecture.R2.H2
-- Credit: @vovakirdan

/-!
Radcliffe's comparison, core step. The stacking idea is from @marcusbuffett
(PR 9176, h=k+1). Here we use a set of digit slots and work at every period
h with 8h+e ≤ 9k, including reserved trailing zeros.

When h=k+t, write 10^h−1 = c d. The missing s=9t+e positions are the
top s places of the ninth row. To stack jc, one only needs the top s digits
of jc. They are exactly the first s fractional digits of j/d. This removes
h from the first problem. In particular we certify the width-18 case for
101 ≤ d ≤ 999 unconditionally. The second problem retains only large orders.
-/
namespace OMA.R_OeisA4290_conjecture_R2_H2_R3

open Finset

lemma expand10 (n : ℕ) : ∀ t, ∑ j ∈ range t, (n / 10 ^ j % 10) * 10 ^ j = n % 10 ^ t := by
  intro t
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih => rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]; ring

lemma slots {h s : ℕ} (sh : s ≤ h) :
    (∑ i ∈ range h, if i < h-s then 9 else 8 : ℕ) = 9*h-s := by
  conv_lhs =>
    arg 1
    rw [show h = (h-s)+s by omega]
  rw [sum_range_add]
  have low : (∑ i ∈ range (h-s), if i < h-s then 9 else 8 : ℕ) = (h-s)*9 := by
    calc
      _ = ∑ _i ∈ range (h-s), (9 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        rw [if_pos (mem_range.mp hi)]
      _ = _ := by simp
  rw [low]
  simp only [not_lt.mpr (Nat.le_add_right _ _), if_false, sum_const, card_range, smul_eq_mul]
  omega

/-- Each column is a stack of occupied positions. No two columns overlap. -/
lemma stack {h x c s L : ℕ} (hp : 0 < h) (xp : 0 < x) (xb : x < 10 ^ h)
    (cx : c ∣ x) (per : c ∣ 10 ^ h - 1) (sh : s ≤ h) (len : 9*h-s ≤ L)
    (caps : ∀ i < h, x / 10 ^ i % 10 ≤ if i < h-s then 9 else 8)
    (gap : 9*h-s < L ∨ ∃ i < h, x / 10 ^ i % 10 < if i < h-s then 9 else 8) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ range L ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  let a := fun i : ℕ => x / 10 ^ i % 10
  let M := (range h).sigma (fun i => range (a i))
  let pos := fun z : (Σ _ : ℕ, ℕ) => z.1 + h * z.2
  have inj : Set.InjOn pos (M : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨i,u⟩ hu ⟨j,v⟩ hv he
    have ih := mem_range.mp (mem_sigma.mp hu).1
    have jh := mem_range.mp (mem_sigma.mp hv).1
    change i < h at ih
    change j < h at jh
    change i + h*u = j + h*v at he
    have eq := congrArg (fun w => w % h) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ih, Nat.mod_eq_of_lt jh] at eq
    subst j
    have := Nat.mul_left_cancel hp (Nat.add_left_cancel he)
    subst v
    rfl
  have hx : ∑ i ∈ range h, a i * 10 ^ i = x :=
    (expand10 x h).trans (Nat.mod_eq_of_lt xb)
  have non : M.Nonempty := by
    by_contra em
    have hz : ∀ i ∈ range h, a i = 0 := by
      intro i hi
      by_contra ne
      exact em ⟨⟨i,0⟩, mem_sigma.mpr ⟨hi, mem_range.mpr (Nat.pos_of_ne_zero ne)⟩⟩
    rw [sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])] at hx
    omega
  refine ⟨M.image pos, non.image pos, ?_, ?_⟩
  · have sub : M.image pos ⊆ range L := by
      intro m hm
      obtain ⟨⟨i,u⟩, hi, rfl⟩ := mem_image.mp hm
      have ih : i < h := mem_range.mp (mem_sigma.mp hi).1
      have ua : u < x / 10 ^ i % 10 := mem_range.mp (mem_sigma.mp hi).2
      have bound := caps i ih
      apply mem_range.mpr
      change i + h * u < L
      split at bound
      · have := Nat.mul_le_mul_left h (show u ≤ 8 by omega)
        omega
      · have := Nat.mul_le_mul_left h (show u ≤ 7 by omega)
        omega
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => ?_⟩
    have card := congrArg Finset.card eq
    rw [card_image_of_injOn inj, card_range] at card
    dsimp only [M] at card
    rw [card_sigma] at card
    simp only [card_range] at card
    have le (i : ℕ) (hi : i ∈ range h) : a i ≤ if i < h-s then 9 else 8 :=
      caps i (mem_range.mp hi)
    rcases gap with small | ⟨i, ih, less⟩
    · have lt := sum_le_sum le
      rw [card, slots sh] at lt
      omega
    · have lt := sum_lt_sum le ⟨i, mem_range.mpr ih, less⟩
      rw [card, slots sh] at lt
      omega
  · have eh : 10 ^ h ≡ 1 [MOD c] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow h 10 (by decide))).mpr per).symm
    rw [sum_image inj, sum_sigma]
    apply Nat.modEq_zero_iff_dvd.mp
    refine Nat.ModEq.trans (b := ∑ i ∈ range h, a i * 10 ^ i) ?_
      (by rw [hx]; exact Nat.modEq_zero_iff_dvd.mpr cx)
    apply Nat.ModEq.sum
    intro i hi
    have er : a i * 10 ^ i = ∑ _j ∈ range (a i), (10 : ℕ) ^ i := by simp
    rw [er]
    apply Nat.ModEq.sum
    intro j _
    dsimp [pos]
    rw [pow_add, pow_mul]
    simpa using (eh.pow j).mul_left (10 ^ i)

/-- The constant term in 10^h = cd+1 disappears after division by d. -/
lemma prefix_eq {s h c d j : ℕ} (sh : s ≤ h) (eq : 10 ^ h = c * d + 1) (jd : j < d) :
    c * j / 10 ^ (h-s) = 10 ^ s * j / d := by
  have pos : 0 < d := by omega
  have base : 10 ^ h * j / d = c * j := by
    rw [eq, show (c*d+1)*j = j + d * (c*j) by ring, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt jd, zero_add]
  rw [← base, Nat.div_div_eq_div_mul,
    show 10 ^ h * j = 10 ^ s * j * 10 ^ (h-s) by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le sh],
    Nat.mul_div_mul_right _ _ (by positivity)]

lemma use_prefix {h c d j s : ℕ} (hp : 0 < h) (hc : 0 < c) (eq : 10 ^ h = c * d + 1)
    (hj : 0 < j) (jd : j < d) (sh : s ≤ h)
    (digits : ∀ i < s, 10 ^ s * j / d / 10 ^ i % 10 ≤ 8)
    (gap : ∃ i < s, 10 ^ s * j / d / 10 ^ i % 10 < 8) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ range (9*h-s) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  have per : c ∣ 10 ^ h - 1 := by rw [eq, Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have lt : c*j < 10^h := by
    rw [eq]
    exact (Nat.mul_lt_mul_of_pos_left jd hc).trans (Nat.lt_succ_self _)
  have dig (i : ℕ) :
      c*j / 10 ^ (h-s+i) % 10 = 10 ^ s * j / d / 10 ^ i % 10 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, prefix_eq sh eq jd]
  refine stack hp (Nat.mul_pos hc hj) lt (dvd_mul_right _ _) per sh le_rfl ?_ (Or.inr ?_)
  · intro i hi
    split
    · have := Nat.mod_lt (c*j / 10 ^ i) (by decide : 0 < 10)
      omega
    · have he : h-s+(i-(h-s)) = i := by omega
      have dh := dig (i-(h-s))
      rw [he] at dh
      exact dh.le.trans (digits _ (by omega))
  · obtain ⟨i, hi, hlt⟩ := gap
    refine ⟨h-s+i, by omega, ?_⟩
    rw [if_neg (by omega : ¬ h-s+i < h-s), dig]
    exact hlt

lemma short_stack {h c L : ℕ} (hp : 0 < h) (hc : 0 < c) (hd : c ∣ 10^h-1)
    (len : 9*h ≤ L) (extra : 9*h < L ∨ c < 10^h-1) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ range L ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  have pow : 10 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hp
  have cb := Nat.le_of_dvd (by omega : 0 < 10^h-1) hd
  refine stack (s := 0) hp hc (by omega) (dvd_refl _) hd (by omega) len ?_ ?_
  · intro i hi
    rw [Nat.sub_zero, if_pos hi]
    have := Nat.mod_lt (c / 10 ^ i) (by decide : 0 < 10)
    omega
  · rcases extra with sml | lt
    · exact Or.inl sml
    right
    by_contra! no
    have H (i : ℕ) (hi : i ∈ range h) :
        c / 10 ^ i % 10 * 10 ^ i = 9 * 10 ^ i := by
      have m := no i (mem_range.mp hi)
      rw [Nat.sub_zero, if_pos (mem_range.mp hi)] at m
      have := Nat.mod_lt (c / 10 ^ i) (by decide : 0 < 10)
      rw [show c / 10 ^ i % 10 = 9 by omega]
    have exp := expand10 c h
    rw [sum_congr rfl H, Nat.mod_eq_of_lt (by omega : c < 10 ^ h)] at exp
    have all (r : ℕ) : ∑ i ∈ range r, 9 * (10 : ℕ) ^ i = 10 ^ r - 1 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, ih, pow_succ]
        have := Nat.one_le_pow r 10 (by decide)
        omega
    rw [all] at exp
    omega

lemma factor_size {k t c d e : ℕ} (lt : 2^e*c < 10^k-1)
    (eq : 10^(k+t) = c*d + 1) : 2^e*10^t < d := by
  apply Nat.lt_of_mul_lt_mul_left (a := c)
  have he := Nat.mul_le_mul_right (10^t) (show 2^e*c+2 ≤ 10^k by omega)
  rw [← pow_add, eq, add_mul, show 2^e*c*10^t = c*(2^e*10^t) by ring] at he
  have := Nat.one_le_pow t 10 (by decide)
  omega

/-- Denominator question. It is independent of the original width k. -/
def H1 : Prop :=
  ∀ t e d : ℕ, e ≤ 3 → 0 < 9*t+e → 2^e*10^t < d → d.Coprime 10 →
    d < 10^(9*t+e) → (9*t+e ≠ 18 ∨ 999 < d) →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8

/-- Residual core in which even eight repetitions do not fit. -/
def H2 : Prop :=
  ∀ k c e : ℕ, 0 < k → 0 < c → c.Coprime 10 → e ≤ 3 →
    2^e*c < 10^k-1 →
    (∀ t : ℕ, 0 < t → t+e ≤ 9*k → (e=0 → t < 9*k) → ¬ 9*c ∣ 10^t-1) →
    (∀ h : ℕ, 0 < h → c ∣ 10^h-1 → 9*k < 8*h+e) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9*k-e) ∧
      (e=0 → S ⊂ range (9*k-e)) ∧ c ∣ ∑ i ∈ S, 10^i
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem test18 : ∀ i : Fin 899, let d := i.val + 101
    d.Coprime 10 → ∃ j : Fin 108,
      0 < j.val ∧ j.val < d ∧
        (∀ u : Fin 18, (10^18*j.val / d) / 10^u.val % 10 ≤ 8) ∧
        ∃ u : Fin 18, (10^18*j.val / d) / 10^u.val % 10 < 8 := by
  decide +kernel

lemma numerator (hyp : H1) (t e d : ℕ) (he : e ≤ 3) (pos : 0 < 9*t+e)
    (lb : 2^e*10^t < d) (cop : d.Coprime 10) :
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8 := by
  by_cases huge : 10^(9*t+e) ≤ d
  · have one : 1 < d := (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans_lt lb
    have low : 10^(9*t+e)*1 / d ≤ 1 := by
      rw [mul_one]
      calc
        _ ≤ d/d := Nat.div_le_div_right huge
        _ = 1 := Nat.div_self (by omega)
    have digit (i : ℕ) : 10^(9*t+e)*1 / d / 10^i % 10 ≤ 1 :=
      (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans low)
    exact ⟨1, by decide, one, fun i _ => (digit i).trans (by decide), 0, pos,
      (digit 0).trans_lt (by decide)⟩
  by_cases spec : 9*t+e = 18 ∧ d ≤ 999
  · obtain ⟨width, upper⟩ := spec
    rw [show t = 2 by omega, show e = 0 by omega] at lb
    norm_num at lb
    let i : Fin 899 := ⟨d-101, by omega⟩
    have cert := test18 i
    dsimp only at cert
    rw [show i.val + 101 = d by dsimp [i]; omega] at cert
    obtain ⟨j, jp, jd, cap, u, gap⟩ := cert cop
    rw [width]
    exact ⟨j.val, jp, jd, fun v hv => cap ⟨v,hv⟩, u.val, u.isLt, gap⟩
  exact hyp t e d he pos lb cop (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2.H2 := by
  intro small large k c e hk hc cop he lt nr
  by_cases order : ∀ h : ℕ, 0 < h → c ∣ 10^h-1 → 9*k < 8*h+e
  · exact large k c e hk hc cop he lt nr order
  push Not at order
  obtain ⟨h, hp, hd, fits⟩ := order
  suffices w : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ range (9*k-e) ∧ c ∣ ∑ i ∈ S, 10^i by
    obtain ⟨S, sn, sp, sc⟩ := w
    exact ⟨S, sn, sp.subset, fun _ => sp, sc⟩
  by_cases full : 9*h ≤ 9*k-e
  · apply short_stack hp hc hd full
    by_cases earlier : h < k
    · exact Or.inl (by omega)
    rw [show h = k by omega]
    exact Or.inr ((Nat.le_mul_of_pos_left c (by positivity : 0 < 2^e)).trans_lt lt)
  have size : k ≤ h := by omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨d, ed⟩ := hd
  have pow := Nat.one_le_pow (k+t) 10 (by decide)
  have eq : 10^(k+t) = c*d + 1 := by omega
  have dcop : d.Coprime 10 := by
    have ep : (10^(k+t)-1).Coprime (10^(k+t)-1+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [Nat.sub_add_cancel pow] at ep
    exact (ep.coprime_dvd_left (show d ∣ 10^(k+t)-1 by rw [ed]; exact dvd_mul_left _ _)).coprime_dvd_right
      (dvd_pow_self 10 (by omega : k+t ≠ 0))
  obtain ⟨j, jp, jd, cap, gap⟩ := numerator small t e d he (by omega) (factor_size lt eq) dcop
  rw [show 9*k-e = 9*(k+t)-(9*t+e) by omega]
  exact use_prefix hp hc eq jp jd (by omega : 9*t+e ≤ k+t) cap gap

end OMA.R_OeisA4290_conjecture_R2_H2_R3
