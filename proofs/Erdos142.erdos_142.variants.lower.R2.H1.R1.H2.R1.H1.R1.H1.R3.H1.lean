import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3
open Finset
namespace W

variable {p : ℕ} [Fact p.Prime]

lemma cw (g S : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, g x * S x) ^ 2 ≤ (p : ℝ) * ∑ x, S x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ g S).trans ?_
  have h1 : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have := hg x
          nlinarith [abs_nonneg (g x), sq_abs (g x)]
      _ = p := by simp [card_univ, ZMod.card]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x _ => sq_nonneg _)

lemma qe (F : ZMod p → ℝ) : (∑ d, F d) ^ 2 = ∑ h, ∑ d, F d * F (d + h) := by
  rw [sq, sum_mul_sum]
  rw [sum_comm (f := fun h d => F d * F (d + h))]
  refine sum_congr rfl fun d _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => F d * F d')).symm

lemma si (g : ZMod p → ℝ) (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, g (x + a * d) * R x d = ∑ x, g x * ∑ d, R (x - a * d) d := by
  calc ∑ x, ∑ d, g (x + a * d) * R x d = ∑ d, ∑ x, g (x + a * d) * R x d := sum_comm
    _ = ∑ d, ∑ x, g x * R (x - a * d) d := sum_congr rfl fun d _ => by
        rw [← Equiv.sum_comp (Equiv.addRight (a * d)) (fun x => g x * R (x - a * d) d)]
        simp
    _ = ∑ x, ∑ d, g x * R (x - a * d) d := sum_comm
    _ = ∑ x, g x * ∑ d, R (x - a * d) d := by simp_rw [mul_sum]

lemma ex (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, (∑ d, R (x - a * d) d) ^ 2 = ∑ h, ∑ x, ∑ d, R x d * R (x - a * h) (d + h) := by
  simp_rw [qe]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun x d => R x d * R (x - a * h) (d + h))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (a * d))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

lemma st {ι : Type*} [Fintype ι] (g : ι → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (a : ZMod p) (R : ι → ZMod p → ZMod p → ℝ) :
    (∑ i, ∑ x, ∑ d, g i (x + a * d) * R i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * p * ∑ i, ∑ h, ∑ x, ∑ d, R i x d * R i (x - a * h) (d + h) := by
  refine (sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i => ∑ x, ∑ d, g i (x + a * d) * R i x d)).trans ?_
  rw [card_univ, mul_assoc]
  gcongr
  rw [mul_sum]
  gcongr with i
  rw [si, ← ex]
  exact cw _ _ (hg i)

lemma sh (x a h b d : ZMod p) : x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
  ring

lemma am {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

def Cb (f : ZMod p → ℝ) (y a b c : ZMod p) : ℝ :=
  f y * f (y + a) * f (y + b) * f (y + a + b) *
    f (y + c) * f (y + a + c) * f (y + b + c) * f (y + a + b + c)

lemma ca (f : ZMod p → ℝ) (y a b c : ZMod p) : Cb f y a b c =
    f y * f (y + a) * f (y + b) * f (y + b + a) *
      (f (y + c) * f (y + c + a) * f (y + c + b) * f (y + c + b + a)) := by
  unfold Cb
  rw [show y + c + b + a = y + a + b + c by ring, show y + b + a = y + a + b by ring,
    show y + c + a = y + a + c by ring, show y + c + b = y + b + c by ring]
  ring

lemma s3 {ι : Type*} [Fintype ι] {F G : ι → ZMod p → ZMod p → ℝ}
    (H : ∀ i x d, F i x d = G i x d) :
    ∑ i, ∑ x, ∑ d, F i x d = ∑ i, ∑ x, ∑ d, G i x d :=
  sum_congr rfl fun i _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun d _ => H i x d

lemma sl (Φ : ZMod p → ℝ) (c : ZMod p) : ∑ x, ∑ d, Φ (x + c * d) = p * ∑ x, Φ x := by
  rw [sum_comm]
  have : ∀ d, ∑ x, Φ (x + c * d) = ∑ x, Φ x := fun d => Equiv.sum_comp (Equiv.addRight (c * d)) Φ
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma rs (u : ZMod p) (hu : u ≠ 0) (F : ZMod p → ℝ) : ∑ h, F (u * h) = ∑ h, F h :=
  Equiv.sum_comp (Equiv.mulLeft₀ u hu) F

theorem gvn (c₀ c₁ c₂ c₃ : ZMod p) (hu0 : c₃ - c₀ ≠ 0) (hu1 : c₃ - c₁ ≠ 0) (hu2 : c₃ - c₂ ≠ 0)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ) (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1)
    (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
  have e1 : (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 2
      ≤ p * ∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h))) := by
    have e := st (ι := Unit) (fun _ => f₀) (fun _ => hf₀) c₀
      (fun _ x d => f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d))
    simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul, sh] at e
    refine Eq.trans_le ?_ (e.trans_eq ?_)
    · congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
    · congr 1
      exact s3 fun h x d => by ring
  have e2 : (∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))) ^ 2 ≤
      p * p * ∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1))) := by
    have e := st (fun h y => f₁ y * f₁ (y + (c₁ - c₀) * h))
      (fun h y => am (hf₁ _) (hf₁ _)) c₁
      (fun h x d => (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))
    simp only [ZMod.card, sh] at e
    refine e.trans_eq ?_
    simp only [Fintype.sum_prod_type]
    congr 1
    exact sum_congr rfl fun h _ => s3 fun h' x d => by ring
  have e3 : (∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))) ^ 2 ≤
      p * p * p * ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) := by
    have e := st (fun (hh : ZMod p × ZMod p) y => f₂ y * f₂ (y + (c₂ - c₀) * hh.1) *
          (f₂ (y + (c₂ - c₁) * hh.2) * f₂ (y + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1)))
      (fun hh y => am (am (hf₂ _) (hf₂ _))
        (am (hf₂ _) (hf₂ _))) c₂
      (fun hh x d => f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sh] at e
    refine e.trans_eq ?_
    congr 1
    exact sum_congr rfl fun hh _ => s3 fun h x d => by rw [ca]; ring
  have q4 : ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) =
      p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
    simp only [Fintype.sum_prod_type]
    calc _ = ∑ h₁, ∑ h₂, ∑ h₃, (p : ℝ) *
          ∑ x, Cb f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) :=
          sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ =>
            sum_congr rfl fun h₃ _ => sl
              (fun y => Cb f₃ y ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃)) c₃
      _ = p * ∑ h₁, ∑ h₂, ∑ h₃,
          ∑ x, Cb f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) := by
          simp only [mul_sum]
      _ = p * ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x h₁ h₂ h₃ := by
          congr 1
          rw [rs _ hu0 (fun a => ∑ h₂, ∑ h₃,
            ∑ x, Cb f₃ x a ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃))]
          refine sum_congr rfl fun h₁ _ => ?_
          rw [rs _ hu1 (fun b => ∑ h₃, ∑ x, Cb f₃ x h₁ b ((c₃ - c₂) * h₃))]
          refine sum_congr rfl fun h₂ _ => ?_
          exact rs _ hu2 (fun c => ∑ x, Cb f₃ x h₁ h₂ c)
      _ = p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
          congr 1
          calc _ = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
                Cb f₃ x h₁ h₂ h₃ :=
                sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => sum_comm
            _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
                Cb f₃ x h₁ h₂ h₃ :=
                sum_congr rfl fun h₁ _ => sum_comm
            _ = _ := sum_comm
  set L := ∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  set S1 := ∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))
  set S2 := ∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))
  set T := ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃
  rw [q4] at e3
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have a1 : L ^ 4 ≤ (p : ℝ) ^ 4 * S2 := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (p * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) e1 2
      _ = (p : ℝ) ^ 2 * S1 ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * (p * p * S2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (p : ℝ) ^ 4 * S2 := by ring
  calc L ^ 8 = (L ^ 4) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 4 * S2) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    _ = (p : ℝ) ^ 8 * S2 ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 8 * (p * p * p * (p * T)) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = (p : ℝ) ^ 12 * T := by ring

lemma pk (T₁ T₂ T₃ T₄ Q B : ℝ) (hQ : 0 ≤ Q) (hs : T₁ + T₂ + T₃ + T₄ ≤ -(Q / 2))
    (b₁ : T₁ ^ 8 ≤ B) (b₂ : T₂ ^ 8 ≤ B) (b₃ : T₃ ^ 8 ≤ B) (b₄ : T₄ ^ 8 ≤ B) :
    (Q / 8) ^ 8 ≤ B := by
  by_contra hc
  have k (T : ℝ) (hb : T ^ 8 ≤ B) : -(Q / 8) < T := not_le.1 fun hT => hc <|
    (pow_le_pow_left₀ (by positivity) (le_neg.1 hT) 8).trans (by rwa [Even.neg_pow (by decide)])
  linarith [k _ b₁, k _ b₂, k _ b₃, k _ b₄]

lemma ct {q : ℕ} [Fact q.Prime] (E : Finset (ZMod q))
    (hE : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    ∑ x : ZMod q, ∑ d : ZMod q,
      (if x + 0 * d ∈ E then (1 : ℝ) else 0) * (if x + 1 * d ∈ E then (1 : ℝ) else 0) *
      (if x + 2 * d ∈ E then (1 : ℝ) else 0) * (if x + 3 * d ∈ E then (1 : ℝ) else 0)
      = (E.card : ℝ) := by
  rw [sum_comm, sum_eq_single (0 : ZMod q) (fun d _ hd => sum_eq_zero fun x _ => ?_) (by simp)]
  · simp
  split_ifs with h0 h1 h2 h3 <;> try simp
  exact hE ⟨x, d, hd, fun i hi => by interval_cases i <;> simp_all⟩

theorem key {q : ℕ} [Fact q.Prime] (E : Finset (ZMod q))
    (hE : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E)
    (α : ℝ) (hαd : α = (E.card : ℝ) / (q : ℝ))
    (f : ZMod q → ℝ) (hf : f = fun x => (if x ∈ E then (1 : ℝ) else 0) - α)
    (h2 : 2 ≤ α ^ 3 * (q : ℝ)) :
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤ ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f x h₁ h₂ h₃ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hc := (card_lt_iff_ne_univ E).2 fun hu => hE ⟨0, 1, one_ne_zero, fun i _ => by simp [hu]⟩
  rw [ZMod.card] at hc
  replace hc : (E.card : ℝ) + 1 ≤ q := by exact_mod_cast hc
  have hcq : (E.card : ℝ) = α * q := by rw [hαd, div_mul_cancel₀ _ hqpos.ne']
  have hα0 : 0 ≤ α := by rw [hαd]; exact div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by nlinarith
  have hq4 : 4 ≤ q := by
    by_contra h
    have : (q : ℝ) ≤ 3 := by exact_mod_cast (by omega : q ≤ 3)
    have : α * 3 ≤ 2 := by nlinarith
    nlinarith [mul_nonneg hα0 hα0]
  have n (a b : ℕ) (h : a < 4 ∧ b < 4 ∧ a ≠ b) : (b : ZMod q) - a ≠ 0 := by
    rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨I, hI⟩ : ∃ I : ZMod q → ℝ, I = fun x => if x ∈ E then (1 : ℝ) else 0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ZMod q → ℝ, A = fun _ => α := ⟨_, rfl⟩
  have hI1 (x) : |I x| ≤ 1 := by rw [hI]; dsimp; split_ifs <;> simp
  have hA1 (x) : |A x| ≤ 1 := by rw [hA, abs_le]; constructor <;> linarith
  have b₁ := gvn (1 : ZMod q) 2 3 0 (by simp)
    (by simpa using n 2 0 (by omega)) (by simpa using n 3 0 (by omega)) I I I f hI1 hI1 hI1
  have b₂ := gvn (0 : ZMod q) 2 3 1 (by simp)
    (by simpa using n 2 1 (by omega)) (by simpa using n 3 1 (by omega)) A I I f hA1 hI1 hI1
  have b₃ := gvn (0 : ZMod q) 1 3 2 (by simpa using n 0 2 (by omega))
    (by simpa using n 1 2 (by omega)) (by simpa using n 3 2 (by omega)) A A I f hA1 hA1 hI1
  have b₄ := gvn (0 : ZMod q) 1 2 3 (by simpa using n 0 3 (by omega))
    (by simpa using n 1 3 (by omega)) (by simpa using n 2 3 (by omega)) A A A f hA1 hA1 hA1
  have tele : (E.card : ℝ) =
      (∑ x, ∑ d, I (x + 1 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 0 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 1 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * A (x + 1 * d) * I (x + 3 * d) * f (x + 2 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * A (x + 1 * d) * A (x + 2 * d) * f (x + 3 * d)) +
      α ^ 4 * (q : ℝ) ^ 2 := by
    rw [← ct E hE, show α ^ 4 * (q : ℝ) ^ 2 = ∑ x : ZMod q, ∑ d : ZMod q, α ^ 4 by
      simp [ZMod.card]; ring]
    simp only [← sum_add_distrib]
    subst hI hA hf
    exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
  have hsum : α * q ≤ α ^ 4 * (q : ℝ) ^ 2 / 2 := by
    have : 2 * α ≤ α ^ 4 * q := by nlinarith
    nlinarith
  have fin := pk _ _ _ _ (α ^ 4 * (q : ℝ) ^ 2) _ (by positivity) (by linarith) b₁ b₂ b₃ b₄
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < q ^ 12)
  linarith [show (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) = (α ^ 4 * (q : ℝ) ^ 2 / 8) ^ 8 by ring]

end W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro q _ E hE α f h2
  exact W.key E hE α rfl f rfl h2
