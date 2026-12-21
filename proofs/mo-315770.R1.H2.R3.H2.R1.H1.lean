import OMAReductions.R_mo_315770_R1_H2_R3_H2_R1
import Mathlib

/-!
Sun's shifted reciprocal sum on three distinct primes.
Adapted from the two-dimensional proof mo-315770.R1.H2.R3.H1.
Each interval is either a singleton or an unbounded ray.
-/
namespace ThreePrimes
open Finset

def F (p q r a b c : ℕ) : ℚ :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), ∑ k ∈ range (c+1),
    1 / ((p:ℚ)^i * (q:ℚ)^j * (r:ℚ)^k + 1)

def R (p a : ℕ) : ℚ := ∑ i ∈ range (a+1), 1 / (p:ℚ)^i

def U (p a : ℕ) (fixed : Bool) : ℚ :=
  if fixed then R p a else (p:ℚ)/(p-1:ℚ)

lemma cap {p i a : ℕ} (hp : 1 < p) (e : Bool) (he : e = false ∨ i = a) :
    R p a ≤ U p i e := by
  cases e
  · have h : (1:ℚ) < p := by exact_mod_cast hp
    have h0 : (0:ℚ) < p := by linarith
    have hh : (p:ℚ)⁻¹ < 1 := (inv_lt_one₀ h0).mpr h
    simp only [U, Bool.false_eq_true, if_false, R, one_div, ← inv_pow]
    rw [geom_sum_eq hh.ne]
    apply (div_le_iff_of_neg (sub_neg.mpr hh)).mpr
    have hp1 : (0:ℚ) < p-1 := by linarith
    rw [show (p:ℚ) / (p-1:ℚ) * ((p:ℚ)⁻¹-1) = -1 by field_simp; ring]
    linarith [pow_pos (inv_pos.mpr h0) (a+1)]
  · simp [U, he.resolve_left (by decide)]

lemma grow {f : ℕ → ℕ → ℕ → ℚ} {i j k a b c : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) (h : ∀ x y z, 0 ≤ f x y z) :
    (∑ x ∈ range (i+1), ∑ y ∈ range (j+1), ∑ z ∈ range (k+1), f x y z) ≤
    ∑ x ∈ range (a+1), ∑ y ∈ range (b+1), ∑ z ∈ range (c+1), f x y z := by
  apply le_trans (b := ∑ x ∈ range (i+1), ∑ y ∈ range (j+1), ∑ z ∈ range (c+1), f x y z)
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun z _ _ => h x y z)
  apply le_trans (b := ∑ x ∈ range (i+1), ∑ y ∈ range (b+1), ∑ z ∈ range (c+1), f x y z)
  · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun y _ _ => sum_nonneg fun z _ => h x y z)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun x _ _ => sum_nonneg fun y _ => sum_nonneg fun z _ => h x y z)

lemma pow_le {p P a i : ℕ} (h : p ≤ P ∨ a = 0) (hi : i ∈ range (a+1)) :
    (p:ℚ)^i ≤ (P:ℚ)^i := by
  rcases h with h|h
  · gcongr
  · rw [show i = 0 by simp at hi; omega]; simp

lemma base_le {p q r P Q T a b c : ℕ} (hp : p ≤ P ∨ a = 0)
    (hq : q ≤ Q ∨ b = 0) (hr : r ≤ T ∨ c = 0) :
    F P Q T a b c ≤ F p q r a b c := by
  unfold F
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  have hi' := pow_le hp hi
  have hj' := pow_le hq hj
  have hk' := pow_le hr hk
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (mul_le_mul (mul_le_mul hi' hj' (by positivity) (by positivity))
      hk' (by positivity) (by positivity)) _)

lemma delta (p q r a b c : ℕ) : R p a * R q b * R r c - F p q r a b c =
    ∑ x ∈ range (a+1), ∑ y ∈ range (b+1), ∑ z ∈ range (c+1),
      (1 / ((p:ℚ)^x * (q:ℚ)^y * (r:ℚ)^z) - 1 / ((p:ℚ)^x * (q:ℚ)^y * (r:ℚ)^z + 1)) := by
  unfold R F
  rw [sum_mul, sum_mul]
  simp only [mul_sum, sum_sub_distrib, div_mul_div_comm, one_mul]
  simp only [sum_mul, div_mul_div_comm, one_mul]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

lemma upper {p q r a b c i j k : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c) (e f g : Bool)
    (he : e = false ∨ i = a) (hf : f = false ∨ j = b) (hg : g = false ∨ k = c) :
    F p q r a b c ≤ F p q r i j k + U p i e * U q j f * U r k g - R p i * R q j * R r k := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have h : R p i * R q j * R r k - F p q r i j k ≤ R p a * R q b * R r c - F p q r a b c := by
    rw [delta,delta]
    exact grow hi hj hk (fun x y z => sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by linarith)))
  have rp : 0 ≤ R p a := by unfold R; positivity
  have rq : 0 ≤ R q b := by unfold R; positivity
  have rr : 0 ≤ R r c := by unfold R; positivity
  have pq := mul_le_mul (cap hp e he) (cap hq f hf) rq (rp.trans (cap hp e he))
  linarith [mul_le_mul pq (cap hr g hg) rr ((mul_nonneg rp rq).trans pq)]

def Holds (i : ℕ) (e : Bool) (x : ℕ) : Prop := i ≤ x ∧ (e = false ∨ i = x)

def Safe (P Q T i j k : ℕ) (l m n e f g : Bool) : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
    Holds P l p → Holds Q m q → Holds T n r →
    Holds i e a → Holds j f b → Holds k g c → ∀ z : ℤ, F p q r a b c ≠ z

lemma low {P p a i : ℕ} {l e : Bool} (h : Holds P l p) (u : Holds i e a) :
    (if l then i else 0) ≤ a ∧ (p ≤ P ∨ (if l then i else 0) = 0) := by
  rcases h with ⟨_,h|h⟩
  · simp [h]
  · subst p
    split <;> simp [u.1]

variable {P Q T i j k : ℕ} {l m n e f g : Bool}

lemma box (w : ℤ)
    (test : (1 < P ∧ 1 < Q ∧ 1 < T) ∧
      (w:ℚ) < F P Q T (if l then i else 0) (if m then j else 0) (if n then k else 0) ∧
      F P Q T i j k + U P i e * U Q j f * U T k g - R P i * R Q j * R T k < (w:ℚ)+1) :
    Safe P Q T i j k l m n e f g := by
  rintro p q r a b c _ _ _ _ _ hp hq hr ha hb hc z hz
  obtain ⟨⟨hP,hQ,hT⟩,lo,up⟩ := test
  obtain ⟨hu,hu'⟩ := low hp ha
  obtain ⟨hv,hv'⟩ := low hq hb
  obtain ⟨hw,hw'⟩ := low hr hc
  have lower : (w:ℚ) < z := by
    rw [← hz]
    exact (lo.trans_le (base_le hu' hv' hw')).trans_le
      (grow hu hv hw (fun x y t => by positivity))
  have higher : (z:ℚ) < ↑(w+1 : ℤ) := by
    rw [← hz, Int.cast_add, Int.cast_one]
    exact (base_le (.inl hp.1) (.inl hq.1) (.inl hr.1)).trans_lt
      ((upper hP hQ hT ha.1 hb.1 hc.1 e f g ha.2 hb.2 hc.2).trans_lt up)
  have : w < z := by exact_mod_cast lower
  have : z < w+1 := by exact_mod_cast higher
  omega

lemma fork {x i : ℕ} (h : Holds i false x) : Holds i true x ∨ Holds (i+1) false x := by
  unfold Holds at *
  rcases h with ⟨h,_⟩
  rcases h.eq_or_lt with he|hl
  · exact .inl ⟨h,.inr he⟩
  · exact .inr ⟨hl,.inl rfl⟩

def Gap (i j : ℕ) := ∀ p : ℕ, p.Prime → i < p → j ≤ p

lemma spliti
    (a₀ : Safe P Q T i j k l m n true f g)
    (a₁ : Safe P Q T (i+1) j k l m n false f g) :
    Safe P Q T i j k l m n false f g := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork ha with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr he hb hc
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr ht hb hc

lemma splitj
    (a₀ : Safe P Q T i j k l m n e true g)
    (a₁ : Safe P Q T i (j+1) k l m n e false g) :
    Safe P Q T i j k l m n e false g := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork hb with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr ha he hc
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr ha ht hc

lemma splitk
    (a₀ : Safe P Q T i j k l m n e f true)
    (a₁ : Safe P Q T i j (k+1) l m n e f false) :
    Safe P Q T i j k l m n e f false := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork hc with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr ha hb he
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq hr ha hb ht

lemma splitP (P₁ : ℕ) (gap0 : Gap P P₁) (Q₁ : ℕ) (gap1 : Gap P₁ Q₁) (T₁ : ℕ) (gap2 : Gap Q₁ T₁)
    (a₀ : Safe P Q T i j k true false false e f g)
    (a₁ : Safe P₁ Q₁ T₁ i j k false false false e f g) :
    Safe P Q T i j k false false false e f g := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork hp with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr he hq hr ha hb hc
  have h0 := gap0 _ h₁ ht.1
  have h1 := gap1 _ h₂ (lt_of_le_of_lt h0 pq)
  have h2 := gap2 _ h₃ (lt_of_le_of_lt h1 qr)
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr ⟨h0,.inl rfl⟩ ⟨h1,.inl rfl⟩ ⟨h2,.inl rfl⟩ ha hb hc

lemma splitQ (Q₁ : ℕ) (gap1 : Gap Q Q₁) (T₁ : ℕ) (gap2 : Gap Q₁ T₁)
    (a₀ : Safe P Q T i j k l true false e f g)
    (a₁ : Safe P Q₁ T₁ i j k l false false e f g) :
    Safe P Q T i j k l false false e f g := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork hq with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp he hr ha hb hc
  have h1 := gap1 _ h₂ ht.1
  have h2 := gap2 _ h₃ (lt_of_le_of_lt h1 qr)
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp ⟨h1,.inl rfl⟩ ⟨h2,.inl rfl⟩ ha hb hc

lemma splitT (T₁ : ℕ) (gap2 : Gap T T₁)
    (a₀ : Safe P Q T i j k l m true e f g)
    (a₁ : Safe P Q T₁ i j k l m false e f g) :
    Safe P Q T i j k l m false e f g := by
  intro p q r a b c h₁ h₂ h₃ pq qr hp hq hr ha hb hc
  rcases fork hr with he|ht
  · exact a₀ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq he ha hb hc
  have h2 := gap2 _ h₃ ht.1
  exact a₁ _ _ _ _ _ _ h₁ h₂ h₃ pq qr hp hq ⟨h2,.inl rfl⟩ ha hb hc

private theorem gap2 : Gap 2 3 := by
  intro x _ h; exact h
private theorem gap3 : Gap 3 5 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap5 : Gap 5 7 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap7 : Gap 7 11 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap11 : Gap 11 13 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap13 : Gap 13 17 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap17 : Gap 17 19 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap19 : Gap 19 23 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap23 : Gap 23 29 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap29 : Gap 29 31 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap31 : Gap 31 37 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap37 : Gap 37 41 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap41 : Gap 41 43 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap43 : Gap 43 47 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap47 : Gap 47 53 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap53 : Gap 53 59 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap59 : Gap 59 61 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap61 : Gap 61 67 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap67 : Gap 67 71 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap71 : Gap 71 73 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap73 : Gap 73 79 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap79 : Gap 79 83 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap83 : Gap 83 89 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap89 : Gap 89 97 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap97 : Gap 97 101 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap101 : Gap 101 103 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap103 : Gap 103 107 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap107 : Gap 107 109 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap109 : Gap 109 113 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap113 : Gap 113 127 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap127 : Gap 127 131 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap131 : Gap 131 137 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap137 : Gap 137 139 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap139 : Gap 139 149 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap149 : Gap 149 151 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap151 : Gap 151 157 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap157 : Gap 157 163 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap163 : Gap 163 167 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap167 : Gap 167 173 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap173 : Gap 173 179 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap179 : Gap 179 181 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap181 : Gap 181 191 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap191 : Gap 191 193 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap193 : Gap 193 197 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap197 : Gap 197 199 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap199 : Gap 199 211 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap211 : Gap 211 223 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap223 : Gap 223 227 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap227 : Gap 227 229 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap229 : Gap 229 233 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap233 : Gap 233 239 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap239 : Gap 239 241 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap241 : Gap 241 251 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap251 : Gap 251 257 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap257 : Gap 257 263 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap263 : Gap 263 269 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx
private theorem gap269 : Gap 269 271 := by
  intro x hx h; by_contra! hlt; interval_cases x; norm_num at hx
private theorem gap271 : Gap 271 277 := by
  intro x hx h; by_contra! hlt; interval_cases x <;> norm_num at hx

private theorem b0 : Safe 2 3 5 1 1 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b1 : Safe 2 3 5 2 1 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b2 : Safe 2 3 5 2 1 2 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b3 : Safe 2 3 5 2 1 1 true true true true true false :=
  splitk b1 b2
private theorem b4 : Safe 2 3 5 2 2 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b5 : Safe 2 3 5 2 1 1 true true true true false false :=
  splitj b3 b4
private theorem b6 : Safe 2 3 5 3 1 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b7 : Safe 2 3 5 2 1 1 true true true false false false :=
  spliti b5 b6
private theorem b8 : Safe 2 3 7 2 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b9 : Safe 2 3 7 2 2 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b10 : Safe 2 3 7 2 1 1 true true true true false false :=
  splitj b8 b9
private theorem b11 : Safe 2 3 7 3 1 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b12 : Safe 2 3 7 3 1 2 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b13 : Safe 2 3 7 3 1 1 true true true true true false :=
  splitk b11 b12
private theorem b14 : Safe 2 3 7 4 1 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b15 : Safe 2 3 7 3 1 1 true true true false true false :=
  spliti b13 b14
private theorem b16 : Safe 2 3 7 3 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b17 : Safe 2 3 7 3 1 1 true true true false false false :=
  splitj b15 b16
private theorem b18 : Safe 2 3 7 2 1 1 true true true false false false :=
  spliti b10 b17
private theorem b19 : Safe 2 3 11 2 1 1 true true false true true false :=
  box 1 (by decide +kernel)
private theorem b20 : Safe 2 3 11 2 2 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b21 : Safe 2 3 11 2 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b22 : Safe 2 3 11 2 4 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b23 : Safe 2 3 11 2 5 1 true true true true false true :=
  box 2 (by decide +kernel)
private theorem b24 : Safe 2 3 11 2 4 1 true true true true false true :=
  splitj b22 b23
private theorem b25 : Safe 2 3 11 2 4 2 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b26 : Safe 2 3 11 2 4 1 true true true true false false :=
  splitk b24 b25
private theorem b27 : Safe 2 3 11 2 3 1 true true true true false false :=
  splitj b21 b26
private theorem b28 : Safe 2 3 11 2 2 1 true true true true false false :=
  splitj b20 b27
private theorem b29 : Safe 2 3 13 2 2 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b30 : Safe 2 3 11 2 2 1 true true false true false false :=
  splitT 13 gap11 b28 b29
private theorem b31 : Safe 2 3 11 2 1 1 true true false true false false :=
  splitj b19 b30
private theorem b32 : Safe 2 3 11 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b33 : Safe 2 3 11 4 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b34 : Safe 2 3 11 5 1 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b35 : Safe 2 3 11 4 1 1 true true true false true false :=
  spliti b33 b34
private theorem b36 : Safe 2 3 11 3 1 1 true true true false true false :=
  spliti b32 b35
private theorem b37 : Safe 2 3 13 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b38 : Safe 2 3 13 4 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b39 : Safe 2 3 13 5 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b40 : Safe 2 3 13 6 1 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b41 : Safe 2 3 13 6 1 2 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b42 : Safe 2 3 13 6 1 1 true true true true true false :=
  splitk b40 b41
private theorem b43 : Safe 2 3 13 7 1 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b44 : Safe 2 3 13 6 1 1 true true true false true false :=
  spliti b42 b43
private theorem b45 : Safe 2 3 13 5 1 1 true true true false true false :=
  spliti b39 b44
private theorem b46 : Safe 2 3 13 4 1 1 true true true false true false :=
  spliti b38 b45
private theorem b47 : Safe 2 3 13 3 1 1 true true true false true false :=
  spliti b37 b46
private theorem b48 : Safe 2 3 17 3 1 1 true true false false true false :=
  box 1 (by decide +kernel)
private theorem b49 : Safe 2 3 13 3 1 1 true true false false true false :=
  splitT 17 gap13 b47 b48
private theorem b50 : Safe 2 3 11 3 1 1 true true false false true false :=
  splitT 13 gap11 b36 b49
private theorem b51 : Safe 2 3 11 3 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b52 : Safe 2 3 13 3 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b53 : Safe 2 3 17 3 2 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b54 : Safe 2 3 19 3 2 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b55 : Safe 2 3 19 3 3 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b56 : Safe 2 3 19 3 2 1 true true true true false false :=
  splitj b54 b55
private theorem b57 : Safe 2 3 23 3 2 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b58 : Safe 2 3 23 3 3 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b59 : Safe 2 3 23 3 2 1 true true true true false false :=
  splitj b57 b58
private theorem b60 : Safe 2 3 29 3 2 1 true true false true true false :=
  box 1 (by decide +kernel)
private theorem b61 : Safe 2 3 29 3 3 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b62 : Safe 2 3 31 3 3 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b63 : Safe 2 3 37 3 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b64 : Safe 2 3 37 3 4 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b65 : Safe 2 3 37 3 3 1 true true true true false false :=
  splitj b63 b64
private theorem b66 : Safe 2 3 41 3 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b67 : Safe 2 3 41 3 4 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b68 : Safe 2 3 41 3 3 1 true true true true false false :=
  splitj b66 b67
private theorem b69 : Safe 2 3 43 3 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b70 : Safe 2 3 43 3 4 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b71 : Safe 2 3 43 3 3 1 true true true true false false :=
  splitj b69 b70
private theorem b72 : Safe 2 3 47 3 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b73 : Safe 2 3 47 3 4 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b74 : Safe 2 3 47 3 5 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b75 : Safe 2 3 47 3 4 1 true true true true false false :=
  splitj b73 b74
private theorem b76 : Safe 2 3 47 3 3 1 true true true true false false :=
  splitj b72 b75
private theorem b77 : Safe 2 3 53 3 3 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b78 : Safe 2 3 53 3 4 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b79 : Safe 2 3 53 3 5 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b80 : Safe 2 3 53 3 6 1 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b81 : Safe 2 3 53 3 5 1 true true true true false false :=
  splitj b79 b80
private theorem b82 : Safe 2 3 53 3 4 1 true true true true false false :=
  splitj b78 b81
private theorem b83 : Safe 2 3 53 3 3 1 true true true true false false :=
  splitj b77 b82
private theorem b84 : Safe 2 3 59 3 3 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b85 : Safe 2 3 53 3 3 1 true true false true false false :=
  splitT 59 gap53 b83 b84
private theorem b86 : Safe 2 3 47 3 3 1 true true false true false false :=
  splitT 53 gap47 b76 b85
private theorem b87 : Safe 2 3 43 3 3 1 true true false true false false :=
  splitT 47 gap43 b71 b86
private theorem b88 : Safe 2 3 41 3 3 1 true true false true false false :=
  splitT 43 gap41 b68 b87
private theorem b89 : Safe 2 3 37 3 3 1 true true false true false false :=
  splitT 41 gap37 b65 b88
private theorem b90 : Safe 2 3 31 3 3 1 true true false true false false :=
  splitT 37 gap31 b62 b89
private theorem b91 : Safe 2 3 29 3 3 1 true true false true false false :=
  splitT 31 gap29 b61 b90
private theorem b92 : Safe 2 3 29 3 2 1 true true false true false false :=
  splitj b60 b91
private theorem b93 : Safe 2 3 23 3 2 1 true true false true false false :=
  splitT 29 gap23 b59 b92
private theorem b94 : Safe 2 3 19 3 2 1 true true false true false false :=
  splitT 23 gap19 b56 b93
private theorem b95 : Safe 2 3 17 3 2 1 true true false true false false :=
  splitT 19 gap17 b53 b94
private theorem b96 : Safe 2 3 17 4 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b97 : Safe 2 3 19 4 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b98 : Safe 2 3 23 4 2 1 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b99 : Safe 2 3 29 4 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b100 : Safe 2 3 31 4 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b101 : Safe 2 3 37 4 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b102 : Safe 2 3 41 4 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b103 : Safe 2 3 43 4 2 1 true true false true true false :=
  box 1 (by decide +kernel)
private theorem b104 : Safe 2 3 41 4 2 1 true true false true true false :=
  splitT 43 gap41 b102 b103
private theorem b105 : Safe 2 3 37 4 2 1 true true false true true false :=
  splitT 41 gap37 b101 b104
private theorem b106 : Safe 2 3 37 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b107 : Safe 2 3 41 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b108 : Safe 2 3 43 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b109 : Safe 2 3 47 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b110 : Safe 2 3 53 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b111 : Safe 2 3 59 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b112 : Safe 2 3 61 5 2 1 true true true false true false :=
  box 2 (by decide +kernel)
private theorem b113 : Safe 2 3 67 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b114 : Safe 2 3 71 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b115 : Safe 2 3 73 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b116 : Safe 2 3 79 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b117 : Safe 2 3 83 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b118 : Safe 2 3 89 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b119 : Safe 2 3 97 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b120 : Safe 2 3 101 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b121 : Safe 2 3 103 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b122 : Safe 2 3 107 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b123 : Safe 2 3 109 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b124 : Safe 2 3 113 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b125 : Safe 2 3 127 5 2 1 true true true true true false :=
  box 2 (by decide +kernel)
private theorem b126 : Safe 2 3 131 5 2 1 true true false true true false :=
  box 1 (by decide +kernel)
private theorem b127 : Safe 2 3 127 5 2 1 true true false true true false :=
  splitT 131 gap127 b125 b126
private theorem b128 : Safe 2 3 113 5 2 1 true true false true true false :=
  splitT 127 gap113 b124 b127
private theorem b129 : Safe 2 3 109 5 2 1 true true false true true false :=
  splitT 113 gap109 b123 b128
private theorem b130 : Safe 2 3 107 5 2 1 true true false true true false :=
  splitT 109 gap107 b122 b129
private theorem b131 : Safe 2 3 103 5 2 1 true true false true true false :=
  splitT 107 gap103 b121 b130
private theorem b132 : Safe 2 3 101 5 2 1 true true false true true false :=
  splitT 103 gap101 b120 b131
private theorem b133 : Safe 2 3 97 5 2 1 true true false true true false :=
  splitT 101 gap97 b119 b132
private theorem b134 : Safe 2 3 89 5 2 1 true true false true true false :=
  splitT 97 gap89 b118 b133
private theorem b135 : Safe 2 3 83 5 2 1 true true false true true false :=
  splitT 89 gap83 b117 b134
private theorem b136 : Safe 2 3 79 5 2 1 true true false true true false :=
  splitT 83 gap79 b116 b135
private theorem b137 : Safe 2 3 73 5 2 1 true true false true true false :=
  splitT 79 gap73 b115 b136
private theorem b138 : Safe 2 3 71 5 2 1 true true false true true false :=
  splitT 73 gap71 b114 b137
private theorem b139 : Safe 2 3 67 5 2 1 true true false true true false :=
  splitT 71 gap67 b113 b138
private theorem b140 : Safe 2 3 67 6 2 1 true true false false true false :=
  box 2 (by decide +kernel)
private theorem b141 : Safe 2 3 67 5 2 1 true true false false true false :=
  spliti b139 b140
private theorem b142 : Safe 2 3 61 5 2 1 true true false false true false :=
  splitT 67 gap61 b112 b141
private theorem b143 : Safe 2 3 59 5 2 1 true true false false true false :=
  splitT 61 gap59 b111 b142
private theorem b144 : Safe 2 3 53 5 2 1 true true false false true false :=
  splitT 59 gap53 b110 b143
private theorem b145 : Safe 2 3 47 5 2 1 true true false false true false :=
  splitT 53 gap47 b109 b144
private theorem b146 : Safe 2 3 43 5 2 1 true true false false true false :=
  splitT 47 gap43 b108 b145
private theorem b147 : Safe 2 3 41 5 2 1 true true false false true false :=
  splitT 43 gap41 b107 b146
private theorem b148 : Safe 2 3 37 5 2 1 true true false false true false :=
  splitT 41 gap37 b106 b147
private theorem b149 : Safe 2 3 37 4 2 1 true true false false true false :=
  spliti b105 b148
private theorem b150 : Safe 2 3 31 4 2 1 true true false false true false :=
  splitT 37 gap31 b100 b149
private theorem b151 : Safe 2 3 29 4 2 1 true true false false true false :=
  splitT 31 gap29 b99 b150
private theorem b152 : Safe 2 3 29 4 3 1 true true false false false false :=
  box 2 (by decide +kernel)
private theorem b153 : Safe 2 3 29 4 2 1 true true false false false false :=
  splitj b151 b152
private theorem b154 : Safe 2 3 23 4 2 1 true true false false false false :=
  splitT 29 gap23 b98 b153
private theorem b155 : Safe 2 3 19 4 2 1 true true false false false false :=
  splitT 23 gap19 b97 b154
private theorem b156 : Safe 2 3 17 4 2 1 true true false false false false :=
  splitT 19 gap17 b96 b155
private theorem b157 : Safe 2 3 17 3 2 1 true true false false false false :=
  spliti b95 b156
private theorem b158 : Safe 2 3 13 3 2 1 true true false false false false :=
  splitT 17 gap13 b52 b157
private theorem b159 : Safe 2 3 11 3 2 1 true true false false false false :=
  splitT 13 gap11 b51 b158
private theorem b160 : Safe 2 3 11 3 1 1 true true false false false false :=
  splitj b50 b159
private theorem b161 : Safe 2 3 11 2 1 1 true true false false false false :=
  spliti b31 b160
private theorem b162 : Safe 2 3 7 2 1 1 true true false false false false :=
  splitT 11 gap7 b18 b161
private theorem b163 : Safe 2 3 5 2 1 1 true true false false false false :=
  splitT 7 gap5 b7 b162
private theorem b164 : Safe 2 3 5 1 1 1 true true false false false false :=
  spliti b0 b163
private theorem b165 : Safe 2 5 7 1 1 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b166 : Safe 2 7 11 1 1 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b167 : Safe 2 11 13 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b168 : Safe 2 11 17 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b169 : Safe 2 11 19 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b170 : Safe 2 11 23 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b171 : Safe 2 11 29 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b172 : Safe 2 11 31 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b173 : Safe 2 11 37 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b174 : Safe 2 11 41 1 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b175 : Safe 2 11 41 1 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b176 : Safe 2 11 41 1 1 1 true true true true true false :=
  splitk b174 b175
private theorem b177 : Safe 2 11 41 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b178 : Safe 2 11 41 1 1 1 true true true true false false :=
  splitj b176 b177
private theorem b179 : Safe 2 11 43 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b180 : Safe 2 11 43 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b181 : Safe 2 11 43 1 1 1 true true true true false false :=
  splitj b179 b180
private theorem b182 : Safe 2 11 47 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b183 : Safe 2 11 47 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b184 : Safe 2 11 47 1 1 1 true true true true false false :=
  splitj b182 b183
private theorem b185 : Safe 2 11 53 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b186 : Safe 2 11 53 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b187 : Safe 2 11 53 1 1 1 true true true true false false :=
  splitj b185 b186
private theorem b188 : Safe 2 11 59 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b189 : Safe 2 11 59 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b190 : Safe 2 11 59 1 1 1 true true true true false false :=
  splitj b188 b189
private theorem b191 : Safe 2 11 61 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b192 : Safe 2 11 61 1 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b193 : Safe 2 11 61 1 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b194 : Safe 2 11 61 1 2 1 true true true true false false :=
  splitj b192 b193
private theorem b195 : Safe 2 11 61 1 1 1 true true true true false false :=
  splitj b191 b194
private theorem b196 : Safe 2 11 67 1 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b197 : Safe 2 11 61 1 1 1 true true false true false false :=
  splitT 67 gap61 b195 b196
private theorem b198 : Safe 2 11 59 1 1 1 true true false true false false :=
  splitT 61 gap59 b190 b197
private theorem b199 : Safe 2 11 53 1 1 1 true true false true false false :=
  splitT 59 gap53 b187 b198
private theorem b200 : Safe 2 11 47 1 1 1 true true false true false false :=
  splitT 53 gap47 b184 b199
private theorem b201 : Safe 2 11 43 1 1 1 true true false true false false :=
  splitT 47 gap43 b181 b200
private theorem b202 : Safe 2 11 41 1 1 1 true true false true false false :=
  splitT 43 gap41 b178 b201
private theorem b203 : Safe 2 11 37 1 1 1 true true false true false false :=
  splitT 41 gap37 b173 b202
private theorem b204 : Safe 2 11 31 1 1 1 true true false true false false :=
  splitT 37 gap31 b172 b203
private theorem b205 : Safe 2 11 29 1 1 1 true true false true false false :=
  splitT 31 gap29 b171 b204
private theorem b206 : Safe 2 11 23 1 1 1 true true false true false false :=
  splitT 29 gap23 b170 b205
private theorem b207 : Safe 2 11 19 1 1 1 true true false true false false :=
  splitT 23 gap19 b169 b206
private theorem b208 : Safe 2 11 17 1 1 1 true true false true false false :=
  splitT 19 gap17 b168 b207
private theorem b209 : Safe 2 11 13 1 1 1 true true false true false false :=
  splitT 17 gap13 b167 b208
private theorem b210 : Safe 2 13 17 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b211 : Safe 2 13 19 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b212 : Safe 2 13 23 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b213 : Safe 2 13 29 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b214 : Safe 2 13 29 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b215 : Safe 2 13 29 1 1 1 true true true true false false :=
  splitj b213 b214
private theorem b216 : Safe 2 13 31 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b217 : Safe 2 13 31 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b218 : Safe 2 13 31 1 1 1 true true true true false false :=
  splitj b216 b217
private theorem b219 : Safe 2 13 37 1 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b220 : Safe 2 13 31 1 1 1 true true false true false false :=
  splitT 37 gap31 b218 b219
private theorem b221 : Safe 2 13 29 1 1 1 true true false true false false :=
  splitT 31 gap29 b215 b220
private theorem b222 : Safe 2 13 23 1 1 1 true true false true false false :=
  splitT 29 gap23 b212 b221
private theorem b223 : Safe 2 13 19 1 1 1 true true false true false false :=
  splitT 23 gap19 b211 b222
private theorem b224 : Safe 2 13 17 1 1 1 true true false true false false :=
  splitT 19 gap17 b210 b223
private theorem b225 : Safe 2 17 19 1 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b226 : Safe 2 17 19 1 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b227 : Safe 2 17 19 1 1 1 true true true true true false :=
  splitk b225 b226
private theorem b228 : Safe 2 17 19 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b229 : Safe 2 17 19 1 1 1 true true true true false false :=
  splitj b227 b228
private theorem b230 : Safe 2 17 23 1 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b231 : Safe 2 17 19 1 1 1 true true false true false false :=
  splitT 23 gap19 b229 b230
private theorem b232 : Safe 2 19 23 1 1 1 true false false true false false :=
  box 0 (by decide +kernel)
private theorem b233 : Safe 2 17 19 1 1 1 true false false true false false :=
  splitQ 19 gap17 23 gap19 b231 b232
private theorem b234 : Safe 2 13 17 1 1 1 true false false true false false :=
  splitQ 17 gap13 19 gap17 b224 b233
private theorem b235 : Safe 2 11 13 1 1 1 true false false true false false :=
  splitQ 13 gap11 17 gap13 b209 b234
private theorem b236 : Safe 2 7 11 1 1 1 true false false true false false :=
  splitQ 11 gap7 13 gap11 b166 b235
private theorem b237 : Safe 2 5 7 1 1 1 true false false true false false :=
  splitQ 7 gap5 11 gap7 b165 b236
private theorem b238 : Safe 2 5 7 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b239 : Safe 2 5 7 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b240 : Safe 2 5 7 4 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b241 : Safe 2 5 7 4 2 1 true true true true false true :=
  box 1 (by decide +kernel)
private theorem b242 : Safe 2 5 7 4 2 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b243 : Safe 2 5 7 4 3 2 true true true true false false :=
  box 2 (by decide +kernel)
private theorem b244 : Safe 2 5 7 4 2 2 true true true true false false :=
  splitj b242 b243
private theorem b245 : Safe 2 5 7 4 2 1 true true true true false false :=
  splitk b241 b244
private theorem b246 : Safe 2 5 7 5 2 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b247 : Safe 2 5 7 5 3 1 true true true true true true :=
  box 1 (by decide +kernel)
private theorem b248 : Safe 2 5 7 5 4 1 true true true true false true :=
  box 2 (by decide +kernel)
private theorem b249 : Safe 2 5 7 5 3 1 true true true true false true :=
  splitj b247 b248
private theorem b250 : Safe 2 5 7 5 2 1 true true true true false true :=
  splitj b246 b249
private theorem b251 : Safe 2 5 7 6 2 1 true true true false false true :=
  box 2 (by decide +kernel)
private theorem b252 : Safe 2 5 7 5 2 1 true true true false false true :=
  spliti b250 b251
private theorem b253 : Safe 2 5 7 5 2 2 true true true false false false :=
  box 2 (by decide +kernel)
private theorem b254 : Safe 2 5 7 5 2 1 true true true false false false :=
  splitk b252 b253
private theorem b255 : Safe 2 5 7 4 2 1 true true true false false false :=
  spliti b245 b254
private theorem b256 : Safe 2 5 7 4 1 1 true true true false false false :=
  splitj b240 b255
private theorem b257 : Safe 2 5 7 3 1 1 true true true false false false :=
  spliti b239 b256
private theorem b258 : Safe 2 5 7 2 1 1 true true true false false false :=
  spliti b238 b257
private theorem b259 : Safe 2 5 11 2 1 1 true true false false false false :=
  box 1 (by decide +kernel)
private theorem b260 : Safe 2 5 7 2 1 1 true true false false false false :=
  splitT 11 gap7 b258 b259
private theorem b261 : Safe 2 7 11 2 1 1 true false false false false false :=
  box 1 (by decide +kernel)
private theorem b262 : Safe 2 5 7 2 1 1 true false false false false false :=
  splitQ 7 gap5 11 gap7 b260 b261
private theorem b263 : Safe 2 5 7 1 1 1 true false false false false false :=
  spliti b237 b262
private theorem b264 : Safe 2 3 5 1 1 1 true false false false false false :=
  splitQ 5 gap3 7 gap5 b164 b263
private theorem b265 : Safe 3 5 7 1 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b266 : Safe 3 5 11 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b267 : Safe 3 5 13 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b268 : Safe 3 5 17 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b269 : Safe 3 5 19 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b270 : Safe 3 5 23 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b271 : Safe 3 5 29 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b272 : Safe 3 5 31 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b273 : Safe 3 5 37 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b274 : Safe 3 5 41 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b275 : Safe 3 5 43 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b276 : Safe 3 5 47 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b277 : Safe 3 5 53 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b278 : Safe 3 5 59 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b279 : Safe 3 5 61 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b280 : Safe 3 5 67 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b281 : Safe 3 5 71 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b282 : Safe 3 5 73 1 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b283 : Safe 3 5 79 1 1 1 true true false true true false :=
  box 0 (by decide +kernel)
private theorem b284 : Safe 3 5 73 1 1 1 true true false true true false :=
  splitT 79 gap73 b282 b283
private theorem b285 : Safe 3 5 71 1 1 1 true true false true true false :=
  splitT 73 gap71 b281 b284
private theorem b286 : Safe 3 5 67 1 1 1 true true false true true false :=
  splitT 71 gap67 b280 b285
private theorem b287 : Safe 3 5 61 1 1 1 true true false true true false :=
  splitT 67 gap61 b279 b286
private theorem b288 : Safe 3 5 59 1 1 1 true true false true true false :=
  splitT 61 gap59 b278 b287
private theorem b289 : Safe 3 5 53 1 1 1 true true false true true false :=
  splitT 59 gap53 b277 b288
private theorem b290 : Safe 3 5 47 1 1 1 true true false true true false :=
  splitT 53 gap47 b276 b289
private theorem b291 : Safe 3 5 43 1 1 1 true true false true true false :=
  splitT 47 gap43 b275 b290
private theorem b292 : Safe 3 5 41 1 1 1 true true false true true false :=
  splitT 43 gap41 b274 b291
private theorem b293 : Safe 3 5 37 1 1 1 true true false true true false :=
  splitT 41 gap37 b273 b292
private theorem b294 : Safe 3 5 31 1 1 1 true true false true true false :=
  splitT 37 gap31 b272 b293
private theorem b295 : Safe 3 5 29 1 1 1 true true false true true false :=
  splitT 31 gap29 b271 b294
private theorem b296 : Safe 3 5 29 1 2 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b297 : Safe 3 5 29 1 1 1 true true false true false false :=
  splitj b295 b296
private theorem b298 : Safe 3 5 23 1 1 1 true true false true false false :=
  splitT 29 gap23 b270 b297
private theorem b299 : Safe 3 5 19 1 1 1 true true false true false false :=
  splitT 23 gap19 b269 b298
private theorem b300 : Safe 3 5 17 1 1 1 true true false true false false :=
  splitT 19 gap17 b268 b299
private theorem b301 : Safe 3 5 13 1 1 1 true true false true false false :=
  splitT 17 gap13 b267 b300
private theorem b302 : Safe 3 5 11 1 1 1 true true false true false false :=
  splitT 13 gap11 b266 b301
private theorem b303 : Safe 3 5 11 2 1 1 true true false false false false :=
  box 1 (by decide +kernel)
private theorem b304 : Safe 3 5 11 1 1 1 true true false false false false :=
  spliti b302 b303
private theorem b305 : Safe 3 5 7 1 1 1 true true false false false false :=
  splitT 11 gap7 b265 b304
private theorem b306 : Safe 3 7 11 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b307 : Safe 3 7 13 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b308 : Safe 3 7 17 1 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b309 : Safe 3 7 19 1 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b310 : Safe 3 7 19 1 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b311 : Safe 3 7 19 1 1 1 true true true true true false :=
  splitk b309 b310
private theorem b312 : Safe 3 7 19 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b313 : Safe 3 7 19 1 1 1 true true true true false false :=
  splitj b311 b312
private theorem b314 : Safe 3 7 23 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b315 : Safe 3 7 23 1 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b316 : Safe 3 7 23 1 1 1 true true true true false false :=
  splitj b314 b315
private theorem b317 : Safe 3 7 29 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b318 : Safe 3 7 29 1 2 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b319 : Safe 3 7 29 1 2 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b320 : Safe 3 7 29 1 2 1 true true true true true false :=
  splitk b318 b319
private theorem b321 : Safe 3 7 29 1 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b322 : Safe 3 7 29 1 2 1 true true true true false false :=
  splitj b320 b321
private theorem b323 : Safe 3 7 29 1 1 1 true true true true false false :=
  splitj b317 b322
private theorem b324 : Safe 3 7 31 1 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b325 : Safe 3 7 31 1 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b326 : Safe 3 7 31 1 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b327 : Safe 3 7 31 1 2 1 true true true true false false :=
  splitj b325 b326
private theorem b328 : Safe 3 7 31 1 1 1 true true true true false false :=
  splitj b324 b327
private theorem b329 : Safe 3 7 37 1 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b330 : Safe 3 7 31 1 1 1 true true false true false false :=
  splitT 37 gap31 b328 b329
private theorem b331 : Safe 3 7 29 1 1 1 true true false true false false :=
  splitT 31 gap29 b323 b330
private theorem b332 : Safe 3 7 23 1 1 1 true true false true false false :=
  splitT 29 gap23 b316 b331
private theorem b333 : Safe 3 7 19 1 1 1 true true false true false false :=
  splitT 23 gap19 b313 b332
private theorem b334 : Safe 3 7 17 1 1 1 true true false true false false :=
  splitT 19 gap17 b308 b333
private theorem b335 : Safe 3 7 13 1 1 1 true true false true false false :=
  splitT 17 gap13 b307 b334
private theorem b336 : Safe 3 7 11 1 1 1 true true false true false false :=
  splitT 13 gap11 b306 b335
private theorem b337 : Safe 3 7 11 2 1 1 true true false false false false :=
  box 1 (by decide +kernel)
private theorem b338 : Safe 3 7 11 1 1 1 true true false false false false :=
  spliti b336 b337
private theorem b339 : Safe 3 11 13 1 1 1 true false false true false false :=
  box 0 (by decide +kernel)
private theorem b340 : Safe 3 11 13 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b341 : Safe 3 11 17 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b342 : Safe 3 11 19 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b343 : Safe 3 11 23 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b344 : Safe 3 11 29 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b345 : Safe 3 11 31 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b346 : Safe 3 11 37 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b347 : Safe 3 11 41 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b348 : Safe 3 11 43 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b349 : Safe 3 11 47 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b350 : Safe 3 11 53 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b351 : Safe 3 11 59 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b352 : Safe 3 11 59 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b353 : Safe 3 11 59 2 1 1 true true true true false false :=
  splitj b351 b352
private theorem b354 : Safe 3 11 61 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b355 : Safe 3 11 61 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b356 : Safe 3 11 61 2 1 1 true true true true false false :=
  splitj b354 b355
private theorem b357 : Safe 3 11 67 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b358 : Safe 3 11 67 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b359 : Safe 3 11 67 2 1 1 true true true true false false :=
  splitj b357 b358
private theorem b360 : Safe 3 11 71 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b361 : Safe 3 11 71 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b362 : Safe 3 11 71 2 1 1 true true true true false false :=
  splitj b360 b361
private theorem b363 : Safe 3 11 73 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b364 : Safe 3 11 73 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b365 : Safe 3 11 73 2 1 1 true true true true false false :=
  splitj b363 b364
private theorem b366 : Safe 3 11 79 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b367 : Safe 3 11 79 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b368 : Safe 3 11 79 2 1 1 true true true true false false :=
  splitj b366 b367
private theorem b369 : Safe 3 11 83 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b370 : Safe 3 11 83 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b371 : Safe 3 11 83 2 1 1 true true true true false false :=
  splitj b369 b370
private theorem b372 : Safe 3 11 89 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b373 : Safe 3 11 89 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b374 : Safe 3 11 89 2 1 1 true true true true false false :=
  splitj b372 b373
private theorem b375 : Safe 3 11 97 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b376 : Safe 3 11 97 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b377 : Safe 3 11 97 2 1 1 true true true true false false :=
  splitj b375 b376
private theorem b378 : Safe 3 11 101 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b379 : Safe 3 11 101 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b380 : Safe 3 11 101 2 1 1 true true true true false false :=
  splitj b378 b379
private theorem b381 : Safe 3 11 103 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b382 : Safe 3 11 103 2 2 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b383 : Safe 3 11 103 2 2 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b384 : Safe 3 11 103 2 2 1 true true true true true false :=
  splitk b382 b383
private theorem b385 : Safe 3 11 103 2 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b386 : Safe 3 11 103 2 2 1 true true true true false false :=
  splitj b384 b385
private theorem b387 : Safe 3 11 103 2 1 1 true true true true false false :=
  splitj b381 b386
private theorem b388 : Safe 3 11 107 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b389 : Safe 3 11 107 2 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b390 : Safe 3 11 107 2 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b391 : Safe 3 11 107 2 2 1 true true true true false false :=
  splitj b389 b390
private theorem b392 : Safe 3 11 107 2 1 1 true true true true false false :=
  splitj b388 b391
private theorem b393 : Safe 3 11 109 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b394 : Safe 3 11 109 2 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b395 : Safe 3 11 109 2 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b396 : Safe 3 11 109 2 2 1 true true true true false false :=
  splitj b394 b395
private theorem b397 : Safe 3 11 109 2 1 1 true true true true false false :=
  splitj b393 b396
private theorem b398 : Safe 3 11 113 2 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b399 : Safe 3 11 109 2 1 1 true true false true false false :=
  splitT 113 gap109 b397 b398
private theorem b400 : Safe 3 11 107 2 1 1 true true false true false false :=
  splitT 109 gap107 b392 b399
private theorem b401 : Safe 3 11 103 2 1 1 true true false true false false :=
  splitT 107 gap103 b387 b400
private theorem b402 : Safe 3 11 101 2 1 1 true true false true false false :=
  splitT 103 gap101 b380 b401
private theorem b403 : Safe 3 11 97 2 1 1 true true false true false false :=
  splitT 101 gap97 b377 b402
private theorem b404 : Safe 3 11 89 2 1 1 true true false true false false :=
  splitT 97 gap89 b374 b403
private theorem b405 : Safe 3 11 83 2 1 1 true true false true false false :=
  splitT 89 gap83 b371 b404
private theorem b406 : Safe 3 11 79 2 1 1 true true false true false false :=
  splitT 83 gap79 b368 b405
private theorem b407 : Safe 3 11 73 2 1 1 true true false true false false :=
  splitT 79 gap73 b365 b406
private theorem b408 : Safe 3 11 71 2 1 1 true true false true false false :=
  splitT 73 gap71 b362 b407
private theorem b409 : Safe 3 11 67 2 1 1 true true false true false false :=
  splitT 71 gap67 b359 b408
private theorem b410 : Safe 3 11 61 2 1 1 true true false true false false :=
  splitT 67 gap61 b356 b409
private theorem b411 : Safe 3 11 59 2 1 1 true true false true false false :=
  splitT 61 gap59 b353 b410
private theorem b412 : Safe 3 11 53 2 1 1 true true false true false false :=
  splitT 59 gap53 b350 b411
private theorem b413 : Safe 3 11 47 2 1 1 true true false true false false :=
  splitT 53 gap47 b349 b412
private theorem b414 : Safe 3 11 43 2 1 1 true true false true false false :=
  splitT 47 gap43 b348 b413
private theorem b415 : Safe 3 11 41 2 1 1 true true false true false false :=
  splitT 43 gap41 b347 b414
private theorem b416 : Safe 3 11 37 2 1 1 true true false true false false :=
  splitT 41 gap37 b346 b415
private theorem b417 : Safe 3 11 31 2 1 1 true true false true false false :=
  splitT 37 gap31 b345 b416
private theorem b418 : Safe 3 11 29 2 1 1 true true false true false false :=
  splitT 31 gap29 b344 b417
private theorem b419 : Safe 3 11 29 3 1 1 true true false false false false :=
  box 1 (by decide +kernel)
private theorem b420 : Safe 3 11 29 2 1 1 true true false false false false :=
  spliti b418 b419
private theorem b421 : Safe 3 11 23 2 1 1 true true false false false false :=
  splitT 29 gap23 b343 b420
private theorem b422 : Safe 3 11 19 2 1 1 true true false false false false :=
  splitT 23 gap19 b342 b421
private theorem b423 : Safe 3 11 17 2 1 1 true true false false false false :=
  splitT 19 gap17 b341 b422
private theorem b424 : Safe 3 11 13 2 1 1 true true false false false false :=
  splitT 17 gap13 b340 b423
private theorem b425 : Safe 3 13 17 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b426 : Safe 3 13 19 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b427 : Safe 3 13 23 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b428 : Safe 3 13 29 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b429 : Safe 3 13 31 2 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b430 : Safe 3 13 37 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b431 : Safe 3 13 37 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b432 : Safe 3 13 37 2 1 1 true true true true false false :=
  splitj b430 b431
private theorem b433 : Safe 3 13 41 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b434 : Safe 3 13 41 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b435 : Safe 3 13 41 2 1 1 true true true true false false :=
  splitj b433 b434
private theorem b436 : Safe 3 13 43 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b437 : Safe 3 13 43 2 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b438 : Safe 3 13 43 2 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b439 : Safe 3 13 43 2 2 1 true true true true false false :=
  splitk b437 b438
private theorem b440 : Safe 3 13 43 2 1 1 true true true true false false :=
  splitj b436 b439
private theorem b441 : Safe 3 13 47 2 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b442 : Safe 3 13 43 2 1 1 true true false true false false :=
  splitT 47 gap43 b440 b441
private theorem b443 : Safe 3 13 41 2 1 1 true true false true false false :=
  splitT 43 gap41 b435 b442
private theorem b444 : Safe 3 13 37 2 1 1 true true false true false false :=
  splitT 41 gap37 b432 b443
private theorem b445 : Safe 3 13 31 2 1 1 true true false true false false :=
  splitT 37 gap31 b429 b444
private theorem b446 : Safe 3 13 29 2 1 1 true true false true false false :=
  splitT 31 gap29 b428 b445
private theorem b447 : Safe 3 13 29 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b448 : Safe 3 13 31 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b449 : Safe 3 13 37 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b450 : Safe 3 13 41 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b451 : Safe 3 13 43 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b452 : Safe 3 13 47 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b453 : Safe 3 13 53 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b454 : Safe 3 13 59 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b455 : Safe 3 13 61 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b456 : Safe 3 13 67 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b457 : Safe 3 13 71 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b458 : Safe 3 13 73 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b459 : Safe 3 13 79 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b460 : Safe 3 13 83 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b461 : Safe 3 13 89 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b462 : Safe 3 13 97 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b463 : Safe 3 13 101 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b464 : Safe 3 13 103 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b465 : Safe 3 13 107 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b466 : Safe 3 13 109 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b467 : Safe 3 13 113 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b468 : Safe 3 13 127 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b469 : Safe 3 13 131 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b470 : Safe 3 13 137 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b471 : Safe 3 13 139 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b472 : Safe 3 13 149 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b473 : Safe 3 13 151 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b474 : Safe 3 13 157 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b475 : Safe 3 13 163 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b476 : Safe 3 13 167 3 1 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b477 : Safe 3 13 173 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b478 : Safe 3 13 179 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b479 : Safe 3 13 181 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b480 : Safe 3 13 191 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b481 : Safe 3 13 193 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b482 : Safe 3 13 197 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b483 : Safe 3 13 199 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b484 : Safe 3 13 211 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b485 : Safe 3 13 223 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b486 : Safe 3 13 227 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b487 : Safe 3 13 229 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b488 : Safe 3 13 233 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b489 : Safe 3 13 239 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b490 : Safe 3 13 241 3 1 1 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b491 : Safe 3 13 251 3 1 1 true true false true true false :=
  box 0 (by decide +kernel)
private theorem b492 : Safe 3 13 241 3 1 1 true true false true true false :=
  splitT 251 gap241 b490 b491
private theorem b493 : Safe 3 13 239 3 1 1 true true false true true false :=
  splitT 241 gap239 b489 b492
private theorem b494 : Safe 3 13 233 3 1 1 true true false true true false :=
  splitT 239 gap233 b488 b493
private theorem b495 : Safe 3 13 229 3 1 1 true true false true true false :=
  splitT 233 gap229 b487 b494
private theorem b496 : Safe 3 13 227 3 1 1 true true false true true false :=
  splitT 229 gap227 b486 b495
private theorem b497 : Safe 3 13 223 3 1 1 true true false true true false :=
  splitT 227 gap223 b485 b496
private theorem b498 : Safe 3 13 211 3 1 1 true true false true true false :=
  splitT 223 gap211 b484 b497
private theorem b499 : Safe 3 13 199 3 1 1 true true false true true false :=
  splitT 211 gap199 b483 b498
private theorem b500 : Safe 3 13 197 3 1 1 true true false true true false :=
  splitT 199 gap197 b482 b499
private theorem b501 : Safe 3 13 193 3 1 1 true true false true true false :=
  splitT 197 gap193 b481 b500
private theorem b502 : Safe 3 13 191 3 1 1 true true false true true false :=
  splitT 193 gap191 b480 b501
private theorem b503 : Safe 3 13 181 3 1 1 true true false true true false :=
  splitT 191 gap181 b479 b502
private theorem b504 : Safe 3 13 179 3 1 1 true true false true true false :=
  splitT 181 gap179 b478 b503
private theorem b505 : Safe 3 13 173 3 1 1 true true false true true false :=
  splitT 179 gap173 b477 b504
private theorem b506 : Safe 3 13 173 3 2 1 true true false true false false :=
  box 1 (by decide +kernel)
private theorem b507 : Safe 3 13 173 3 1 1 true true false true false false :=
  splitj b505 b506
private theorem b508 : Safe 3 13 167 3 1 1 true true false true false false :=
  splitT 173 gap167 b476 b507
private theorem b509 : Safe 3 13 163 3 1 1 true true false true false false :=
  splitT 167 gap163 b475 b508
private theorem b510 : Safe 3 13 157 3 1 1 true true false true false false :=
  splitT 163 gap157 b474 b509
private theorem b511 : Safe 3 13 151 3 1 1 true true false true false false :=
  splitT 157 gap151 b473 b510
private theorem b512 : Safe 3 13 149 3 1 1 true true false true false false :=
  splitT 151 gap149 b472 b511
private theorem b513 : Safe 3 13 139 3 1 1 true true false true false false :=
  splitT 149 gap139 b471 b512
private theorem b514 : Safe 3 13 137 3 1 1 true true false true false false :=
  splitT 139 gap137 b470 b513
private theorem b515 : Safe 3 13 131 3 1 1 true true false true false false :=
  splitT 137 gap131 b469 b514
private theorem b516 : Safe 3 13 127 3 1 1 true true false true false false :=
  splitT 131 gap127 b468 b515
private theorem b517 : Safe 3 13 113 3 1 1 true true false true false false :=
  splitT 127 gap113 b467 b516
private theorem b518 : Safe 3 13 109 3 1 1 true true false true false false :=
  splitT 113 gap109 b466 b517
private theorem b519 : Safe 3 13 107 3 1 1 true true false true false false :=
  splitT 109 gap107 b465 b518
private theorem b520 : Safe 3 13 103 3 1 1 true true false true false false :=
  splitT 107 gap103 b464 b519
private theorem b521 : Safe 3 13 101 3 1 1 true true false true false false :=
  splitT 103 gap101 b463 b520
private theorem b522 : Safe 3 13 97 3 1 1 true true false true false false :=
  splitT 101 gap97 b462 b521
private theorem b523 : Safe 3 13 89 3 1 1 true true false true false false :=
  splitT 97 gap89 b461 b522
private theorem b524 : Safe 3 13 83 3 1 1 true true false true false false :=
  splitT 89 gap83 b460 b523
private theorem b525 : Safe 3 13 83 4 1 1 true true false false false false :=
  box 1 (by decide +kernel)
private theorem b526 : Safe 3 13 83 3 1 1 true true false false false false :=
  spliti b524 b525
private theorem b527 : Safe 3 13 79 3 1 1 true true false false false false :=
  splitT 83 gap79 b459 b526
private theorem b528 : Safe 3 13 73 3 1 1 true true false false false false :=
  splitT 79 gap73 b458 b527
private theorem b529 : Safe 3 13 71 3 1 1 true true false false false false :=
  splitT 73 gap71 b457 b528
private theorem b530 : Safe 3 13 67 3 1 1 true true false false false false :=
  splitT 71 gap67 b456 b529
private theorem b531 : Safe 3 13 61 3 1 1 true true false false false false :=
  splitT 67 gap61 b455 b530
private theorem b532 : Safe 3 13 59 3 1 1 true true false false false false :=
  splitT 61 gap59 b454 b531
private theorem b533 : Safe 3 13 53 3 1 1 true true false false false false :=
  splitT 59 gap53 b453 b532
private theorem b534 : Safe 3 13 47 3 1 1 true true false false false false :=
  splitT 53 gap47 b452 b533
private theorem b535 : Safe 3 13 43 3 1 1 true true false false false false :=
  splitT 47 gap43 b451 b534
private theorem b536 : Safe 3 13 41 3 1 1 true true false false false false :=
  splitT 43 gap41 b450 b535
private theorem b537 : Safe 3 13 37 3 1 1 true true false false false false :=
  splitT 41 gap37 b449 b536
private theorem b538 : Safe 3 13 31 3 1 1 true true false false false false :=
  splitT 37 gap31 b448 b537
private theorem b539 : Safe 3 13 29 3 1 1 true true false false false false :=
  splitT 31 gap29 b447 b538
private theorem b540 : Safe 3 13 29 2 1 1 true true false false false false :=
  spliti b446 b539
private theorem b541 : Safe 3 13 23 2 1 1 true true false false false false :=
  splitT 29 gap23 b427 b540
private theorem b542 : Safe 3 13 19 2 1 1 true true false false false false :=
  splitT 23 gap19 b426 b541
private theorem b543 : Safe 3 13 17 2 1 1 true true false false false false :=
  splitT 19 gap17 b425 b542
private theorem b544 : Safe 3 17 19 2 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b545 : Safe 3 17 23 2 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b546 : Safe 3 17 23 2 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b547 : Safe 3 17 23 2 1 1 true true true true false false :=
  splitj b545 b546
private theorem b548 : Safe 3 17 23 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b549 : Safe 3 17 23 2 1 1 true true true false false false :=
  spliti b547 b548
private theorem b550 : Safe 3 17 29 2 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b551 : Safe 3 17 29 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b552 : Safe 3 17 31 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b553 : Safe 3 17 37 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b554 : Safe 3 17 41 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b555 : Safe 3 17 43 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b556 : Safe 3 17 47 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b557 : Safe 3 17 53 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b558 : Safe 3 17 53 3 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b559 : Safe 3 17 53 3 1 1 true true true true false false :=
  splitj b557 b558
private theorem b560 : Safe 3 17 53 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b561 : Safe 3 17 53 3 1 1 true true true false false false :=
  spliti b559 b560
private theorem b562 : Safe 3 17 59 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b563 : Safe 3 17 59 3 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b564 : Safe 3 17 59 3 1 1 true true true true false false :=
  splitj b562 b563
private theorem b565 : Safe 3 17 59 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b566 : Safe 3 17 59 3 1 1 true true true false false false :=
  spliti b564 b565
private theorem b567 : Safe 3 17 61 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b568 : Safe 3 17 61 3 2 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b569 : Safe 3 17 61 3 3 1 true true true true false true :=
  box 1 (by decide +kernel)
private theorem b570 : Safe 3 17 61 3 2 1 true true true true false true :=
  splitj b568 b569
private theorem b571 : Safe 3 17 61 3 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b572 : Safe 3 17 61 3 2 1 true true true true false false :=
  splitk b570 b571
private theorem b573 : Safe 3 17 61 3 1 1 true true true true false false :=
  splitj b567 b572
private theorem b574 : Safe 3 17 61 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b575 : Safe 3 17 61 3 1 1 true true true false false false :=
  spliti b573 b574
private theorem b576 : Safe 3 17 67 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b577 : Safe 3 17 67 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b578 : Safe 3 17 67 3 1 1 true true true false false false :=
  spliti b576 b577
private theorem b579 : Safe 3 17 71 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b580 : Safe 3 17 71 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b581 : Safe 3 17 71 3 1 1 true true true false false false :=
  spliti b579 b580
private theorem b582 : Safe 3 17 73 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b583 : Safe 3 17 73 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b584 : Safe 3 17 73 3 1 1 true true true false false false :=
  spliti b582 b583
private theorem b585 : Safe 3 17 79 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b586 : Safe 3 17 79 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b587 : Safe 3 17 79 3 1 1 true true true false false false :=
  spliti b585 b586
private theorem b588 : Safe 3 17 83 3 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b589 : Safe 3 17 83 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b590 : Safe 3 17 89 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b591 : Safe 3 17 89 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b592 : Safe 3 17 89 4 1 1 true true true true false false :=
  splitj b590 b591
private theorem b593 : Safe 3 17 89 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b594 : Safe 3 17 89 4 1 1 true true true false false false :=
  spliti b592 b593
private theorem b595 : Safe 3 17 97 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b596 : Safe 3 17 97 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b597 : Safe 3 17 97 4 1 1 true true true true false false :=
  splitj b595 b596
private theorem b598 : Safe 3 17 97 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b599 : Safe 3 17 97 4 1 1 true true true false false false :=
  spliti b597 b598
private theorem b600 : Safe 3 17 101 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b601 : Safe 3 17 101 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b602 : Safe 3 17 101 4 1 1 true true true true false false :=
  splitj b600 b601
private theorem b603 : Safe 3 17 101 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b604 : Safe 3 17 101 4 1 1 true true true false false false :=
  spliti b602 b603
private theorem b605 : Safe 3 17 103 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b606 : Safe 3 17 103 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b607 : Safe 3 17 103 4 1 1 true true true true false false :=
  splitj b605 b606
private theorem b608 : Safe 3 17 103 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b609 : Safe 3 17 103 4 1 1 true true true false false false :=
  spliti b607 b608
private theorem b610 : Safe 3 17 107 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b611 : Safe 3 17 107 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b612 : Safe 3 17 107 4 1 1 true true true true false false :=
  splitj b610 b611
private theorem b613 : Safe 3 17 107 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b614 : Safe 3 17 107 4 1 1 true true true false false false :=
  spliti b612 b613
private theorem b615 : Safe 3 17 109 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b616 : Safe 3 17 109 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b617 : Safe 3 17 109 4 1 1 true true true true false false :=
  splitj b615 b616
private theorem b618 : Safe 3 17 109 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b619 : Safe 3 17 109 4 1 1 true true true false false false :=
  spliti b617 b618
private theorem b620 : Safe 3 17 113 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b621 : Safe 3 17 113 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b622 : Safe 3 17 113 4 1 1 true true true true false false :=
  splitj b620 b621
private theorem b623 : Safe 3 17 113 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b624 : Safe 3 17 113 4 1 1 true true true false false false :=
  spliti b622 b623
private theorem b625 : Safe 3 17 127 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b626 : Safe 3 17 127 4 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b627 : Safe 3 17 127 4 3 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b628 : Safe 3 17 127 4 3 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b629 : Safe 3 17 127 4 3 1 true true true true false false :=
  splitk b627 b628
private theorem b630 : Safe 3 17 127 4 2 1 true true true true false false :=
  splitj b626 b629
private theorem b631 : Safe 3 17 127 4 1 1 true true true true false false :=
  splitj b625 b630
private theorem b632 : Safe 3 17 127 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b633 : Safe 3 17 127 6 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b634 : Safe 3 17 127 5 1 1 true true true false true false :=
  spliti b632 b633
private theorem b635 : Safe 3 17 127 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b636 : Safe 3 17 127 5 1 1 true true true false false false :=
  splitj b634 b635
private theorem b637 : Safe 3 17 127 4 1 1 true true true false false false :=
  spliti b631 b636
private theorem b638 : Safe 3 17 131 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b639 : Safe 3 17 131 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b640 : Safe 3 17 131 6 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b641 : Safe 3 17 131 6 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b642 : Safe 3 17 131 6 1 1 true true true true true false :=
  splitk b640 b641
private theorem b643 : Safe 3 17 131 7 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b644 : Safe 3 17 131 6 1 1 true true true false true false :=
  spliti b642 b643
private theorem b645 : Safe 3 17 131 5 1 1 true true true false true false :=
  spliti b639 b644
private theorem b646 : Safe 3 17 131 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b647 : Safe 3 17 131 5 1 1 true true true false false false :=
  splitj b645 b646
private theorem b648 : Safe 3 17 131 4 1 1 true true true false false false :=
  spliti b638 b647
private theorem b649 : Safe 3 17 137 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b650 : Safe 3 17 137 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b651 : Safe 3 17 137 6 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b652 : Safe 3 17 137 7 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b653 : Safe 3 17 137 8 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b654 : Safe 3 17 137 7 1 1 true true true false true false :=
  spliti b652 b653
private theorem b655 : Safe 3 17 137 6 1 1 true true true false true false :=
  spliti b651 b654
private theorem b656 : Safe 3 17 137 5 1 1 true true true false true false :=
  spliti b650 b655
private theorem b657 : Safe 3 17 137 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b658 : Safe 3 17 137 5 1 1 true true true false false false :=
  splitj b656 b657
private theorem b659 : Safe 3 17 137 4 1 1 true true true false false false :=
  spliti b649 b658
private theorem b660 : Safe 3 17 139 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b661 : Safe 3 17 139 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b662 : Safe 3 17 139 6 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b663 : Safe 3 17 139 7 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b664 : Safe 3 17 139 8 1 1 true true true false true true :=
  box 0 (by decide +kernel)
private theorem b665 : Safe 3 17 139 8 1 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b666 : Safe 3 17 139 9 1 2 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b667 : Safe 3 17 139 8 1 2 true true true false true false :=
  spliti b665 b666
private theorem b668 : Safe 3 17 139 8 1 1 true true true false true false :=
  splitk b664 b667
private theorem b669 : Safe 3 17 139 7 1 1 true true true false true false :=
  spliti b663 b668
private theorem b670 : Safe 3 17 139 6 1 1 true true true false true false :=
  spliti b662 b669
private theorem b671 : Safe 3 17 139 5 1 1 true true true false true false :=
  spliti b661 b670
private theorem b672 : Safe 3 17 139 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b673 : Safe 3 17 139 5 1 1 true true true false false false :=
  splitj b671 b672
private theorem b674 : Safe 3 17 139 4 1 1 true true true false false false :=
  spliti b660 b673
private theorem b675 : Safe 3 17 149 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b676 : Safe 3 17 149 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b677 : Safe 3 17 149 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b678 : Safe 3 17 149 5 1 1 true true true false false false :=
  splitj b676 b677
private theorem b679 : Safe 3 17 149 4 1 1 true true true false false false :=
  spliti b675 b678
private theorem b680 : Safe 3 17 151 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b681 : Safe 3 17 151 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b682 : Safe 3 17 151 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b683 : Safe 3 17 151 5 1 1 true true true false false false :=
  splitj b681 b682
private theorem b684 : Safe 3 17 151 4 1 1 true true true false false false :=
  spliti b680 b683
private theorem b685 : Safe 3 17 157 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b686 : Safe 3 17 157 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b687 : Safe 3 17 157 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b688 : Safe 3 17 157 5 1 1 true true true false false false :=
  splitj b686 b687
private theorem b689 : Safe 3 17 157 4 1 1 true true true false false false :=
  spliti b685 b688
private theorem b690 : Safe 3 17 163 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b691 : Safe 3 17 163 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b692 : Safe 3 17 163 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b693 : Safe 3 17 163 5 1 1 true true true false false false :=
  splitj b691 b692
private theorem b694 : Safe 3 17 163 4 1 1 true true true false false false :=
  spliti b690 b693
private theorem b695 : Safe 3 17 167 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b696 : Safe 3 17 167 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b697 : Safe 3 17 167 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b698 : Safe 3 17 167 5 1 1 true true true false false false :=
  splitj b696 b697
private theorem b699 : Safe 3 17 167 4 1 1 true true true false false false :=
  spliti b695 b698
private theorem b700 : Safe 3 17 173 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b701 : Safe 3 17 173 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b702 : Safe 3 17 173 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b703 : Safe 3 17 173 5 1 1 true true true false false false :=
  splitj b701 b702
private theorem b704 : Safe 3 17 173 4 1 1 true true true false false false :=
  spliti b700 b703
private theorem b705 : Safe 3 17 179 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b706 : Safe 3 17 179 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b707 : Safe 3 17 179 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b708 : Safe 3 17 179 5 1 1 true true true false false false :=
  splitj b706 b707
private theorem b709 : Safe 3 17 179 4 1 1 true true true false false false :=
  spliti b705 b708
private theorem b710 : Safe 3 17 181 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b711 : Safe 3 17 181 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b712 : Safe 3 17 181 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b713 : Safe 3 17 181 5 1 1 true true true false false false :=
  splitj b711 b712
private theorem b714 : Safe 3 17 181 4 1 1 true true true false false false :=
  spliti b710 b713
private theorem b715 : Safe 3 17 191 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b716 : Safe 3 17 191 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b717 : Safe 3 17 191 5 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b718 : Safe 3 17 191 5 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b719 : Safe 3 17 191 5 2 1 true true true true false false :=
  splitj b717 b718
private theorem b720 : Safe 3 17 191 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b721 : Safe 3 17 191 5 2 1 true true true false false false :=
  spliti b719 b720
private theorem b722 : Safe 3 17 191 5 1 1 true true true false false false :=
  splitj b716 b721
private theorem b723 : Safe 3 17 191 4 1 1 true true true false false false :=
  spliti b715 b722
private theorem b724 : Safe 3 17 193 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b725 : Safe 3 17 193 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b726 : Safe 3 17 193 5 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b727 : Safe 3 17 193 5 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b728 : Safe 3 17 193 5 2 1 true true true true false false :=
  splitj b726 b727
private theorem b729 : Safe 3 17 193 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b730 : Safe 3 17 193 5 2 1 true true true false false false :=
  spliti b728 b729
private theorem b731 : Safe 3 17 193 5 1 1 true true true false false false :=
  splitj b725 b730
private theorem b732 : Safe 3 17 193 4 1 1 true true true false false false :=
  spliti b724 b731
private theorem b733 : Safe 3 17 197 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b734 : Safe 3 17 197 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b735 : Safe 3 17 197 5 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b736 : Safe 3 17 197 5 3 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b737 : Safe 3 17 197 5 3 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b738 : Safe 3 17 197 5 4 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b739 : Safe 3 17 197 5 3 2 true true true true false false :=
  splitj b737 b738
private theorem b740 : Safe 3 17 197 5 3 1 true true true true false false :=
  splitk b736 b739
private theorem b741 : Safe 3 17 197 5 2 1 true true true true false false :=
  splitj b735 b740
private theorem b742 : Safe 3 17 197 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b743 : Safe 3 17 197 5 2 1 true true true false false false :=
  spliti b741 b742
private theorem b744 : Safe 3 17 197 5 1 1 true true true false false false :=
  splitj b734 b743
private theorem b745 : Safe 3 17 197 4 1 1 true true true false false false :=
  spliti b733 b744
private theorem b746 : Safe 3 17 199 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b747 : Safe 3 17 199 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b748 : Safe 3 17 199 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b749 : Safe 3 17 199 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b750 : Safe 3 17 199 5 2 1 true true true false false false :=
  spliti b748 b749
private theorem b751 : Safe 3 17 199 5 1 1 true true true false false false :=
  splitj b747 b750
private theorem b752 : Safe 3 17 199 4 1 1 true true true false false false :=
  spliti b746 b751
private theorem b753 : Safe 3 17 211 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b754 : Safe 3 17 211 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b755 : Safe 3 17 211 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b756 : Safe 3 17 211 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b757 : Safe 3 17 211 5 2 1 true true true false false false :=
  spliti b755 b756
private theorem b758 : Safe 3 17 211 5 1 1 true true true false false false :=
  splitj b754 b757
private theorem b759 : Safe 3 17 211 4 1 1 true true true false false false :=
  spliti b753 b758
private theorem b760 : Safe 3 17 223 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b761 : Safe 3 17 223 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b762 : Safe 3 17 223 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b763 : Safe 3 17 223 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b764 : Safe 3 17 223 5 2 1 true true true false false false :=
  spliti b762 b763
private theorem b765 : Safe 3 17 223 5 1 1 true true true false false false :=
  splitj b761 b764
private theorem b766 : Safe 3 17 223 4 1 1 true true true false false false :=
  spliti b760 b765
private theorem b767 : Safe 3 17 227 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b768 : Safe 3 17 227 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b769 : Safe 3 17 227 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b770 : Safe 3 17 227 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b771 : Safe 3 17 227 5 2 1 true true true false false false :=
  spliti b769 b770
private theorem b772 : Safe 3 17 227 5 1 1 true true true false false false :=
  splitj b768 b771
private theorem b773 : Safe 3 17 227 4 1 1 true true true false false false :=
  spliti b767 b772
private theorem b774 : Safe 3 17 229 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b775 : Safe 3 17 229 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b776 : Safe 3 17 229 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b777 : Safe 3 17 229 6 2 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b778 : Safe 3 17 229 6 2 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b779 : Safe 3 17 229 6 2 1 true true true true true false :=
  splitk b777 b778
private theorem b780 : Safe 3 17 229 6 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b781 : Safe 3 17 229 6 2 1 true true true true false false :=
  splitj b779 b780
private theorem b782 : Safe 3 17 229 7 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b783 : Safe 3 17 229 6 2 1 true true true false false false :=
  spliti b781 b782
private theorem b784 : Safe 3 17 229 5 2 1 true true true false false false :=
  spliti b776 b783
private theorem b785 : Safe 3 17 229 5 1 1 true true true false false false :=
  splitj b775 b784
private theorem b786 : Safe 3 17 229 4 1 1 true true true false false false :=
  spliti b774 b785
private theorem b787 : Safe 3 17 233 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b788 : Safe 3 17 233 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b789 : Safe 3 17 233 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b790 : Safe 3 17 233 6 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b791 : Safe 3 17 233 6 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b792 : Safe 3 17 233 6 2 1 true true true true false false :=
  splitj b790 b791
private theorem b793 : Safe 3 17 233 7 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b794 : Safe 3 17 233 6 2 1 true true true false false false :=
  spliti b792 b793
private theorem b795 : Safe 3 17 233 5 2 1 true true true false false false :=
  spliti b789 b794
private theorem b796 : Safe 3 17 233 5 1 1 true true true false false false :=
  splitj b788 b795
private theorem b797 : Safe 3 17 233 4 1 1 true true true false false false :=
  spliti b787 b796
private theorem b798 : Safe 3 17 239 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b799 : Safe 3 17 239 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b800 : Safe 3 17 239 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b801 : Safe 3 17 239 6 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b802 : Safe 3 17 239 6 3 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b803 : Safe 3 17 239 6 2 1 true true true true false false :=
  splitj b801 b802
private theorem b804 : Safe 3 17 239 7 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b805 : Safe 3 17 239 6 2 1 true true true false false false :=
  spliti b803 b804
private theorem b806 : Safe 3 17 239 5 2 1 true true true false false false :=
  spliti b800 b805
private theorem b807 : Safe 3 17 239 5 1 1 true true true false false false :=
  splitj b799 b806
private theorem b808 : Safe 3 17 239 4 1 1 true true true false false false :=
  spliti b798 b807
private theorem b809 : Safe 3 17 241 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b810 : Safe 3 17 241 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b811 : Safe 3 17 241 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b812 : Safe 3 17 241 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b813 : Safe 3 17 241 7 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b814 : Safe 3 17 241 6 2 1 true true true false false false :=
  spliti b812 b813
private theorem b815 : Safe 3 17 241 5 2 1 true true true false false false :=
  spliti b811 b814
private theorem b816 : Safe 3 17 241 5 1 1 true true true false false false :=
  splitj b810 b815
private theorem b817 : Safe 3 17 241 4 1 1 true true true false false false :=
  spliti b809 b816
private theorem b818 : Safe 3 17 251 4 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b819 : Safe 3 17 251 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b820 : Safe 3 17 251 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b821 : Safe 3 17 251 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b822 : Safe 3 17 251 7 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b823 : Safe 3 17 251 8 2 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b824 : Safe 3 17 251 7 2 1 true true true false true false :=
  spliti b822 b823
private theorem b825 : Safe 3 17 251 7 3 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b826 : Safe 3 17 251 7 2 1 true true true false false false :=
  splitj b824 b825
private theorem b827 : Safe 3 17 251 6 2 1 true true true false false false :=
  spliti b821 b826
private theorem b828 : Safe 3 17 251 5 2 1 true true true false false false :=
  spliti b820 b827
private theorem b829 : Safe 3 17 251 5 1 1 true true true false false false :=
  splitj b819 b828
private theorem b830 : Safe 3 17 257 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b831 : Safe 3 17 257 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b832 : Safe 3 17 257 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b833 : Safe 3 17 257 7 2 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b834 : Safe 3 17 257 7 3 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b835 : Safe 3 17 257 7 2 1 true true true false false false :=
  splitj b833 b834
private theorem b836 : Safe 3 17 257 6 2 1 true true true false false false :=
  spliti b832 b835
private theorem b837 : Safe 3 17 257 5 2 1 true true true false false false :=
  spliti b831 b836
private theorem b838 : Safe 3 17 257 5 1 1 true true true false false false :=
  splitj b830 b837
private theorem b839 : Safe 3 17 263 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b840 : Safe 3 17 263 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b841 : Safe 3 17 263 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b842 : Safe 3 17 263 7 2 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b843 : Safe 3 17 263 7 3 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b844 : Safe 3 17 263 8 3 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b845 : Safe 3 17 263 7 3 1 true true true false false false :=
  spliti b843 b844
private theorem b846 : Safe 3 17 263 7 2 1 true true true false false false :=
  splitj b842 b845
private theorem b847 : Safe 3 17 263 6 2 1 true true true false false false :=
  spliti b841 b846
private theorem b848 : Safe 3 17 263 5 2 1 true true true false false false :=
  spliti b840 b847
private theorem b849 : Safe 3 17 263 5 1 1 true true true false false false :=
  splitj b839 b848
private theorem b850 : Safe 3 17 269 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b851 : Safe 3 17 269 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b852 : Safe 3 17 269 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b853 : Safe 3 17 269 7 2 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b854 : Safe 3 17 269 7 3 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b855 : Safe 3 17 269 8 3 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b856 : Safe 3 17 269 9 3 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b857 : Safe 3 17 269 9 3 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b858 : Safe 3 17 269 9 4 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b859 : Safe 3 17 269 9 3 2 true true true true false false :=
  splitj b857 b858
private theorem b860 : Safe 3 17 269 9 3 1 true true true true false false :=
  splitk b856 b859
private theorem b861 : Safe 3 17 269 10 3 1 true true true false true true :=
  box 0 (by decide +kernel)
private theorem b862 : Safe 3 17 269 10 4 1 true true true false false true :=
  box 1 (by decide +kernel)
private theorem b863 : Safe 3 17 269 10 3 1 true true true false false true :=
  splitj b861 b862
private theorem b864 : Safe 3 17 269 10 3 2 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b865 : Safe 3 17 269 10 3 1 true true true false false false :=
  splitk b863 b864
private theorem b866 : Safe 3 17 269 9 3 1 true true true false false false :=
  spliti b860 b865
private theorem b867 : Safe 3 17 269 8 3 1 true true true false false false :=
  spliti b855 b866
private theorem b868 : Safe 3 17 269 7 3 1 true true true false false false :=
  spliti b854 b867
private theorem b869 : Safe 3 17 269 7 2 1 true true true false false false :=
  splitj b853 b868
private theorem b870 : Safe 3 17 269 6 2 1 true true true false false false :=
  spliti b852 b869
private theorem b871 : Safe 3 17 269 5 2 1 true true true false false false :=
  spliti b851 b870
private theorem b872 : Safe 3 17 269 5 1 1 true true true false false false :=
  splitj b850 b871
private theorem b873 : Safe 3 17 271 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b874 : Safe 3 17 271 5 2 1 true true true false false false :=
  box 0 (by decide +kernel)
private theorem b875 : Safe 3 17 271 5 1 1 true true true false false false :=
  splitj b873 b874
private theorem b876 : Safe 3 17 277 5 1 1 true true false false false false :=
  box 0 (by decide +kernel)
private theorem b877 : Safe 3 17 271 5 1 1 true true false false false false :=
  splitT 277 gap271 b875 b876
private theorem b878 : Safe 3 17 269 5 1 1 true true false false false false :=
  splitT 271 gap269 b872 b877
private theorem b879 : Safe 3 17 263 5 1 1 true true false false false false :=
  splitT 269 gap263 b849 b878
private theorem b880 : Safe 3 17 257 5 1 1 true true false false false false :=
  splitT 263 gap257 b838 b879
private theorem b881 : Safe 3 17 251 5 1 1 true true false false false false :=
  splitT 257 gap251 b829 b880
private theorem b882 : Safe 3 17 251 4 1 1 true true false false false false :=
  spliti b818 b881
private theorem b883 : Safe 3 17 241 4 1 1 true true false false false false :=
  splitT 251 gap241 b817 b882
private theorem b884 : Safe 3 17 239 4 1 1 true true false false false false :=
  splitT 241 gap239 b808 b883
private theorem b885 : Safe 3 17 233 4 1 1 true true false false false false :=
  splitT 239 gap233 b797 b884
private theorem b886 : Safe 3 17 229 4 1 1 true true false false false false :=
  splitT 233 gap229 b786 b885
private theorem b887 : Safe 3 17 227 4 1 1 true true false false false false :=
  splitT 229 gap227 b773 b886
private theorem b888 : Safe 3 17 223 4 1 1 true true false false false false :=
  splitT 227 gap223 b766 b887
private theorem b889 : Safe 3 17 211 4 1 1 true true false false false false :=
  splitT 223 gap211 b759 b888
private theorem b890 : Safe 3 17 199 4 1 1 true true false false false false :=
  splitT 211 gap199 b752 b889
private theorem b891 : Safe 3 17 197 4 1 1 true true false false false false :=
  splitT 199 gap197 b745 b890
private theorem b892 : Safe 3 17 193 4 1 1 true true false false false false :=
  splitT 197 gap193 b732 b891
private theorem b893 : Safe 3 17 191 4 1 1 true true false false false false :=
  splitT 193 gap191 b723 b892
private theorem b894 : Safe 3 17 181 4 1 1 true true false false false false :=
  splitT 191 gap181 b714 b893
private theorem b895 : Safe 3 17 179 4 1 1 true true false false false false :=
  splitT 181 gap179 b709 b894
private theorem b896 : Safe 3 17 173 4 1 1 true true false false false false :=
  splitT 179 gap173 b704 b895
private theorem b897 : Safe 3 17 167 4 1 1 true true false false false false :=
  splitT 173 gap167 b699 b896
private theorem b898 : Safe 3 17 163 4 1 1 true true false false false false :=
  splitT 167 gap163 b694 b897
private theorem b899 : Safe 3 17 157 4 1 1 true true false false false false :=
  splitT 163 gap157 b689 b898
private theorem b900 : Safe 3 17 151 4 1 1 true true false false false false :=
  splitT 157 gap151 b684 b899
private theorem b901 : Safe 3 17 149 4 1 1 true true false false false false :=
  splitT 151 gap149 b679 b900
private theorem b902 : Safe 3 17 139 4 1 1 true true false false false false :=
  splitT 149 gap139 b674 b901
private theorem b903 : Safe 3 17 137 4 1 1 true true false false false false :=
  splitT 139 gap137 b659 b902
private theorem b904 : Safe 3 17 131 4 1 1 true true false false false false :=
  splitT 137 gap131 b648 b903
private theorem b905 : Safe 3 17 127 4 1 1 true true false false false false :=
  splitT 131 gap127 b637 b904
private theorem b906 : Safe 3 17 113 4 1 1 true true false false false false :=
  splitT 127 gap113 b624 b905
private theorem b907 : Safe 3 17 109 4 1 1 true true false false false false :=
  splitT 113 gap109 b619 b906
private theorem b908 : Safe 3 17 107 4 1 1 true true false false false false :=
  splitT 109 gap107 b614 b907
private theorem b909 : Safe 3 17 103 4 1 1 true true false false false false :=
  splitT 107 gap103 b609 b908
private theorem b910 : Safe 3 17 101 4 1 1 true true false false false false :=
  splitT 103 gap101 b604 b909
private theorem b911 : Safe 3 17 97 4 1 1 true true false false false false :=
  splitT 101 gap97 b599 b910
private theorem b912 : Safe 3 17 89 4 1 1 true true false false false false :=
  splitT 97 gap89 b594 b911
private theorem b913 : Safe 3 17 83 4 1 1 true true false false false false :=
  splitT 89 gap83 b589 b912
private theorem b914 : Safe 3 17 83 3 1 1 true true false false false false :=
  spliti b588 b913
private theorem b915 : Safe 3 17 79 3 1 1 true true false false false false :=
  splitT 83 gap79 b587 b914
private theorem b916 : Safe 3 17 73 3 1 1 true true false false false false :=
  splitT 79 gap73 b584 b915
private theorem b917 : Safe 3 17 71 3 1 1 true true false false false false :=
  splitT 73 gap71 b581 b916
private theorem b918 : Safe 3 17 67 3 1 1 true true false false false false :=
  splitT 71 gap67 b578 b917
private theorem b919 : Safe 3 17 61 3 1 1 true true false false false false :=
  splitT 67 gap61 b575 b918
private theorem b920 : Safe 3 17 59 3 1 1 true true false false false false :=
  splitT 61 gap59 b566 b919
private theorem b921 : Safe 3 17 53 3 1 1 true true false false false false :=
  splitT 59 gap53 b561 b920
private theorem b922 : Safe 3 17 47 3 1 1 true true false false false false :=
  splitT 53 gap47 b556 b921
private theorem b923 : Safe 3 17 43 3 1 1 true true false false false false :=
  splitT 47 gap43 b555 b922
private theorem b924 : Safe 3 17 41 3 1 1 true true false false false false :=
  splitT 43 gap41 b554 b923
private theorem b925 : Safe 3 17 37 3 1 1 true true false false false false :=
  splitT 41 gap37 b553 b924
private theorem b926 : Safe 3 17 31 3 1 1 true true false false false false :=
  splitT 37 gap31 b552 b925
private theorem b927 : Safe 3 17 29 3 1 1 true true false false false false :=
  splitT 31 gap29 b551 b926
private theorem b928 : Safe 3 17 29 2 1 1 true true false false false false :=
  spliti b550 b927
private theorem b929 : Safe 3 17 23 2 1 1 true true false false false false :=
  splitT 29 gap23 b549 b928
private theorem b930 : Safe 3 17 19 2 1 1 true true false false false false :=
  splitT 23 gap19 b544 b929
private theorem b931 : Safe 3 19 23 2 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b932 : Safe 3 19 23 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b933 : Safe 3 19 23 2 1 1 true true true false false false :=
  spliti b931 b932
private theorem b934 : Safe 3 19 29 2 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b935 : Safe 3 19 29 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b936 : Safe 3 19 31 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b937 : Safe 3 19 37 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b938 : Safe 3 19 41 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b939 : Safe 3 19 41 3 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b940 : Safe 3 19 41 3 1 1 true true true true false false :=
  splitj b938 b939
private theorem b941 : Safe 3 19 41 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b942 : Safe 3 19 41 3 1 1 true true true false false false :=
  spliti b940 b941
private theorem b943 : Safe 3 19 43 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b944 : Safe 3 19 43 3 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b945 : Safe 3 19 43 3 1 1 true true true true false false :=
  splitj b943 b944
private theorem b946 : Safe 3 19 43 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b947 : Safe 3 19 43 3 1 1 true true true false false false :=
  spliti b945 b946
private theorem b948 : Safe 3 19 47 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b949 : Safe 3 19 47 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b950 : Safe 3 19 47 3 1 1 true true true false false false :=
  spliti b948 b949
private theorem b951 : Safe 3 19 53 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b952 : Safe 3 19 53 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b953 : Safe 3 19 53 3 1 1 true true true false false false :=
  spliti b951 b952
private theorem b954 : Safe 3 19 59 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b955 : Safe 3 19 59 4 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b956 : Safe 3 19 59 4 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b957 : Safe 3 19 59 4 1 1 true true true true true false :=
  splitk b955 b956
private theorem b958 : Safe 3 19 59 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b959 : Safe 3 19 59 4 1 1 true true true true false false :=
  splitj b957 b958
private theorem b960 : Safe 3 19 59 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b961 : Safe 3 19 59 4 1 1 true true true false false false :=
  spliti b959 b960
private theorem b962 : Safe 3 19 59 3 1 1 true true true false false false :=
  spliti b954 b961
private theorem b963 : Safe 3 19 61 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b964 : Safe 3 19 61 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b965 : Safe 3 19 61 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b966 : Safe 3 19 61 4 1 1 true true true true false false :=
  splitj b964 b965
private theorem b967 : Safe 3 19 61 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b968 : Safe 3 19 61 4 1 1 true true true false false false :=
  spliti b966 b967
private theorem b969 : Safe 3 19 61 3 1 1 true true true false false false :=
  spliti b963 b968
private theorem b970 : Safe 3 19 67 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b971 : Safe 3 19 67 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b972 : Safe 3 19 67 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b973 : Safe 3 19 67 4 1 1 true true true true false false :=
  splitj b971 b972
private theorem b974 : Safe 3 19 67 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b975 : Safe 3 19 67 4 1 1 true true true false false false :=
  spliti b973 b974
private theorem b976 : Safe 3 19 67 3 1 1 true true true false false false :=
  spliti b970 b975
private theorem b977 : Safe 3 19 71 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b978 : Safe 3 19 71 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b979 : Safe 3 19 71 4 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b980 : Safe 3 19 71 4 2 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b981 : Safe 3 19 71 4 3 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b982 : Safe 3 19 71 4 2 2 true true true true false false :=
  splitj b980 b981
private theorem b983 : Safe 3 19 71 4 2 1 true true true true false false :=
  splitk b979 b982
private theorem b984 : Safe 3 19 71 4 1 1 true true true true false false :=
  splitj b978 b983
private theorem b985 : Safe 3 19 71 5 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b986 : Safe 3 19 71 5 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b987 : Safe 3 19 71 5 1 1 true true true true true false :=
  splitk b985 b986
private theorem b988 : Safe 3 19 71 6 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b989 : Safe 3 19 71 5 1 1 true true true false true false :=
  spliti b987 b988
private theorem b990 : Safe 3 19 71 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b991 : Safe 3 19 71 5 1 1 true true true false false false :=
  splitj b989 b990
private theorem b992 : Safe 3 19 71 4 1 1 true true true false false false :=
  spliti b984 b991
private theorem b993 : Safe 3 19 71 3 1 1 true true true false false false :=
  spliti b977 b992
private theorem b994 : Safe 3 19 73 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b995 : Safe 3 19 73 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b996 : Safe 3 19 73 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b997 : Safe 3 19 73 6 1 1 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b998 : Safe 3 19 73 5 1 1 true true true false true false :=
  spliti b996 b997
private theorem b999 : Safe 3 19 73 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1000 : Safe 3 19 73 5 1 1 true true true false false false :=
  splitj b998 b999
private theorem b1001 : Safe 3 19 73 4 1 1 true true true false false false :=
  spliti b995 b1000
private theorem b1002 : Safe 3 19 73 3 1 1 true true true false false false :=
  spliti b994 b1001
private theorem b1003 : Safe 3 19 79 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1004 : Safe 3 19 79 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1005 : Safe 3 19 79 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1006 : Safe 3 19 79 6 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1007 : Safe 3 19 79 7 1 1 true true true false true true :=
  box 0 (by decide +kernel)
private theorem b1008 : Safe 3 19 79 7 1 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1009 : Safe 3 19 79 8 1 2 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b1010 : Safe 3 19 79 7 1 2 true true true false true false :=
  spliti b1008 b1009
private theorem b1011 : Safe 3 19 79 7 1 1 true true true false true false :=
  splitk b1007 b1010
private theorem b1012 : Safe 3 19 79 6 1 1 true true true false true false :=
  spliti b1006 b1011
private theorem b1013 : Safe 3 19 79 5 1 1 true true true false true false :=
  spliti b1005 b1012
private theorem b1014 : Safe 3 19 79 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1015 : Safe 3 19 79 5 1 1 true true true false false false :=
  splitj b1013 b1014
private theorem b1016 : Safe 3 19 79 4 1 1 true true true false false false :=
  spliti b1004 b1015
private theorem b1017 : Safe 3 19 79 3 1 1 true true true false false false :=
  spliti b1003 b1016
private theorem b1018 : Safe 3 19 83 3 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b1019 : Safe 3 19 83 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1020 : Safe 3 19 83 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1021 : Safe 3 19 83 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1022 : Safe 3 19 83 5 1 1 true true true false false false :=
  splitj b1020 b1021
private theorem b1023 : Safe 3 19 83 4 1 1 true true true false false false :=
  spliti b1019 b1022
private theorem b1024 : Safe 3 19 89 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1025 : Safe 3 19 89 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1026 : Safe 3 19 89 5 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1027 : Safe 3 19 89 5 3 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1028 : Safe 3 19 89 5 3 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1029 : Safe 3 19 89 5 3 1 true true true true false false :=
  splitk b1027 b1028
private theorem b1030 : Safe 3 19 89 5 2 1 true true true true false false :=
  splitj b1026 b1029
private theorem b1031 : Safe 3 19 89 6 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1032 : Safe 3 19 89 5 2 1 true true true false false false :=
  spliti b1030 b1031
private theorem b1033 : Safe 3 19 89 5 1 1 true true true false false false :=
  splitj b1025 b1032
private theorem b1034 : Safe 3 19 89 4 1 1 true true true false false false :=
  spliti b1024 b1033
private theorem b1035 : Safe 3 19 97 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1036 : Safe 3 19 97 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1037 : Safe 3 19 97 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1038 : Safe 3 19 97 6 2 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1039 : Safe 3 19 97 6 3 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1040 : Safe 3 19 97 6 3 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1041 : Safe 3 19 97 6 3 1 true true true true false false :=
  splitk b1039 b1040
private theorem b1042 : Safe 3 19 97 6 2 1 true true true true false false :=
  splitj b1038 b1041
private theorem b1043 : Safe 3 19 97 7 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1044 : Safe 3 19 97 6 2 1 true true true false false false :=
  spliti b1042 b1043
private theorem b1045 : Safe 3 19 97 5 2 1 true true true false false false :=
  spliti b1037 b1044
private theorem b1046 : Safe 3 19 97 5 1 1 true true true false false false :=
  splitj b1036 b1045
private theorem b1047 : Safe 3 19 97 4 1 1 true true true false false false :=
  spliti b1035 b1046
private theorem b1048 : Safe 3 19 101 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1049 : Safe 3 19 101 5 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1050 : Safe 3 19 101 5 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1051 : Safe 3 19 101 6 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1052 : Safe 3 19 101 7 2 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1053 : Safe 3 19 101 8 2 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1054 : Safe 3 19 101 8 3 1 true true true false false true :=
  box 0 (by decide +kernel)
private theorem b1055 : Safe 3 19 101 8 3 2 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1056 : Safe 3 19 101 8 3 1 true true true false false false :=
  splitk b1054 b1055
private theorem b1057 : Safe 3 19 101 8 2 1 true true true false false false :=
  splitj b1053 b1056
private theorem b1058 : Safe 3 19 101 7 2 1 true true true false false false :=
  spliti b1052 b1057
private theorem b1059 : Safe 3 19 101 6 2 1 true true true false false false :=
  spliti b1051 b1058
private theorem b1060 : Safe 3 19 101 5 2 1 true true true false false false :=
  spliti b1050 b1059
private theorem b1061 : Safe 3 19 101 5 1 1 true true true false false false :=
  splitj b1049 b1060
private theorem b1062 : Safe 3 19 101 4 1 1 true true true false false false :=
  spliti b1048 b1061
private theorem b1063 : Safe 3 19 103 4 1 1 true true false false false false :=
  box 0 (by decide +kernel)
private theorem b1064 : Safe 3 19 101 4 1 1 true true false false false false :=
  splitT 103 gap101 b1062 b1063
private theorem b1065 : Safe 3 19 97 4 1 1 true true false false false false :=
  splitT 101 gap97 b1047 b1064
private theorem b1066 : Safe 3 19 89 4 1 1 true true false false false false :=
  splitT 97 gap89 b1034 b1065
private theorem b1067 : Safe 3 19 83 4 1 1 true true false false false false :=
  splitT 89 gap83 b1023 b1066
private theorem b1068 : Safe 3 19 83 3 1 1 true true false false false false :=
  spliti b1018 b1067
private theorem b1069 : Safe 3 19 79 3 1 1 true true false false false false :=
  splitT 83 gap79 b1017 b1068
private theorem b1070 : Safe 3 19 73 3 1 1 true true false false false false :=
  splitT 79 gap73 b1002 b1069
private theorem b1071 : Safe 3 19 71 3 1 1 true true false false false false :=
  splitT 73 gap71 b993 b1070
private theorem b1072 : Safe 3 19 67 3 1 1 true true false false false false :=
  splitT 71 gap67 b976 b1071
private theorem b1073 : Safe 3 19 61 3 1 1 true true false false false false :=
  splitT 67 gap61 b969 b1072
private theorem b1074 : Safe 3 19 59 3 1 1 true true false false false false :=
  splitT 61 gap59 b962 b1073
private theorem b1075 : Safe 3 19 53 3 1 1 true true false false false false :=
  splitT 59 gap53 b953 b1074
private theorem b1076 : Safe 3 19 47 3 1 1 true true false false false false :=
  splitT 53 gap47 b950 b1075
private theorem b1077 : Safe 3 19 43 3 1 1 true true false false false false :=
  splitT 47 gap43 b947 b1076
private theorem b1078 : Safe 3 19 41 3 1 1 true true false false false false :=
  splitT 43 gap41 b942 b1077
private theorem b1079 : Safe 3 19 37 3 1 1 true true false false false false :=
  splitT 41 gap37 b937 b1078
private theorem b1080 : Safe 3 19 31 3 1 1 true true false false false false :=
  splitT 37 gap31 b936 b1079
private theorem b1081 : Safe 3 19 29 3 1 1 true true false false false false :=
  splitT 31 gap29 b935 b1080
private theorem b1082 : Safe 3 19 29 2 1 1 true true false false false false :=
  spliti b934 b1081
private theorem b1083 : Safe 3 19 23 2 1 1 true true false false false false :=
  splitT 29 gap23 b933 b1082
private theorem b1084 : Safe 3 23 29 2 1 1 true true false true false false :=
  box 0 (by decide +kernel)
private theorem b1085 : Safe 3 23 29 3 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1086 : Safe 3 23 31 3 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1087 : Safe 3 23 31 3 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1088 : Safe 3 23 31 3 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1089 : Safe 3 23 31 3 2 1 true true true true false false :=
  splitk b1087 b1088
private theorem b1090 : Safe 3 23 31 3 1 1 true true true true false false :=
  splitj b1086 b1089
private theorem b1091 : Safe 3 23 31 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1092 : Safe 3 23 31 3 1 1 true true true false false false :=
  spliti b1090 b1091
private theorem b1093 : Safe 3 23 37 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1094 : Safe 3 23 37 4 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1095 : Safe 3 23 37 3 1 1 true true true false false false :=
  spliti b1093 b1094
private theorem b1096 : Safe 3 23 41 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1097 : Safe 3 23 41 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1098 : Safe 3 23 41 4 2 1 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1099 : Safe 3 23 41 4 1 1 true true true true false false :=
  splitj b1097 b1098
private theorem b1100 : Safe 3 23 41 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1101 : Safe 3 23 41 4 1 1 true true true false false false :=
  spliti b1099 b1100
private theorem b1102 : Safe 3 23 41 3 1 1 true true true false false false :=
  spliti b1096 b1101
private theorem b1103 : Safe 3 23 43 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1104 : Safe 3 23 43 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1105 : Safe 3 23 43 4 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1106 : Safe 3 23 43 4 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1107 : Safe 3 23 43 4 2 1 true true true true false false :=
  splitk b1105 b1106
private theorem b1108 : Safe 3 23 43 4 1 1 true true true true false false :=
  splitj b1104 b1107
private theorem b1109 : Safe 3 23 43 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1110 : Safe 3 23 43 4 1 1 true true true false false false :=
  spliti b1108 b1109
private theorem b1111 : Safe 3 23 43 3 1 1 true true true false false false :=
  spliti b1103 b1110
private theorem b1112 : Safe 3 23 47 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1113 : Safe 3 23 47 4 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1114 : Safe 3 23 47 5 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1115 : Safe 3 23 47 6 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b1116 : Safe 3 23 47 6 1 2 true true true true true false :=
  box 1 (by decide +kernel)
private theorem b1117 : Safe 3 23 47 6 1 1 true true true true true false :=
  splitk b1115 b1116
private theorem b1118 : Safe 3 23 47 7 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b1119 : Safe 3 23 47 8 1 1 true true true true true true :=
  box 0 (by decide +kernel)
private theorem b1120 : Safe 3 23 47 9 1 1 true true true false true true :=
  box 1 (by decide +kernel)
private theorem b1121 : Safe 3 23 47 8 1 1 true true true false true true :=
  spliti b1119 b1120
private theorem b1122 : Safe 3 23 47 7 1 1 true true true false true true :=
  spliti b1118 b1121
private theorem b1123 : Safe 3 23 47 7 1 2 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b1124 : Safe 3 23 47 7 1 1 true true true false true false :=
  splitk b1122 b1123
private theorem b1125 : Safe 3 23 47 6 1 1 true true true false true false :=
  spliti b1117 b1124
private theorem b1126 : Safe 3 23 47 5 1 1 true true true false true false :=
  spliti b1114 b1125
private theorem b1127 : Safe 3 23 47 5 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1128 : Safe 3 23 47 5 1 1 true true true false false false :=
  splitj b1126 b1127
private theorem b1129 : Safe 3 23 47 4 1 1 true true true false false false :=
  spliti b1113 b1128
private theorem b1130 : Safe 3 23 47 3 1 1 true true true false false false :=
  spliti b1112 b1129
private theorem b1131 : Safe 3 23 53 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1132 : Safe 3 23 53 4 1 1 true true true false false false :=
  box 0 (by decide +kernel)
private theorem b1133 : Safe 3 23 53 3 1 1 true true true false false false :=
  spliti b1131 b1132
private theorem b1134 : Safe 3 23 59 3 1 1 true true false false false false :=
  box 0 (by decide +kernel)
private theorem b1135 : Safe 3 23 53 3 1 1 true true false false false false :=
  splitT 59 gap53 b1133 b1134
private theorem b1136 : Safe 3 23 47 3 1 1 true true false false false false :=
  splitT 53 gap47 b1130 b1135
private theorem b1137 : Safe 3 23 43 3 1 1 true true false false false false :=
  splitT 47 gap43 b1111 b1136
private theorem b1138 : Safe 3 23 41 3 1 1 true true false false false false :=
  splitT 43 gap41 b1102 b1137
private theorem b1139 : Safe 3 23 37 3 1 1 true true false false false false :=
  splitT 41 gap37 b1095 b1138
private theorem b1140 : Safe 3 23 31 3 1 1 true true false false false false :=
  splitT 37 gap31 b1092 b1139
private theorem b1141 : Safe 3 23 29 3 1 1 true true false false false false :=
  splitT 31 gap29 b1085 b1140
private theorem b1142 : Safe 3 23 29 2 1 1 true true false false false false :=
  spliti b1084 b1141
private theorem b1143 : Safe 3 29 31 2 1 1 true false false true false false :=
  box 0 (by decide +kernel)
private theorem b1144 : Safe 3 29 31 3 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1145 : Safe 3 29 31 4 1 1 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1146 : Safe 3 29 31 4 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1147 : Safe 3 29 31 4 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1148 : Safe 3 29 31 4 2 1 true true true true false false :=
  splitk b1146 b1147
private theorem b1149 : Safe 3 29 31 4 1 1 true true true true false false :=
  splitj b1145 b1148
private theorem b1150 : Safe 3 29 31 5 1 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1151 : Safe 3 29 31 4 1 1 true true true false false false :=
  spliti b1149 b1150
private theorem b1152 : Safe 3 29 31 3 1 1 true true true false false false :=
  spliti b1144 b1151
private theorem b1153 : Safe 3 29 37 3 1 1 true true false false false false :=
  box 0 (by decide +kernel)
private theorem b1154 : Safe 3 29 31 3 1 1 true true false false false false :=
  splitT 37 gap31 b1152 b1153
private theorem b1155 : Safe 3 31 37 3 1 1 true false false false false false :=
  box 0 (by decide +kernel)
private theorem b1156 : Safe 3 29 31 3 1 1 true false false false false false :=
  splitQ 31 gap29 37 gap31 b1154 b1155
private theorem b1157 : Safe 3 29 31 2 1 1 true false false false false false :=
  spliti b1143 b1156
private theorem b1158 : Safe 3 23 29 2 1 1 true false false false false false :=
  splitQ 29 gap23 31 gap29 b1142 b1157
private theorem b1159 : Safe 3 19 23 2 1 1 true false false false false false :=
  splitQ 23 gap19 29 gap23 b1083 b1158
private theorem b1160 : Safe 3 17 19 2 1 1 true false false false false false :=
  splitQ 19 gap17 23 gap19 b930 b1159
private theorem b1161 : Safe 3 13 17 2 1 1 true false false false false false :=
  splitQ 17 gap13 19 gap17 b543 b1160
private theorem b1162 : Safe 3 11 13 2 1 1 true false false false false false :=
  splitQ 13 gap11 17 gap13 b424 b1161
private theorem b1163 : Safe 3 11 13 1 1 1 true false false false false false :=
  spliti b339 b1162
private theorem b1164 : Safe 3 7 11 1 1 1 true false false false false false :=
  splitQ 11 gap7 13 gap11 b338 b1163
private theorem b1165 : Safe 3 5 7 1 1 1 true false false false false false :=
  splitQ 7 gap5 11 gap7 b305 b1164
private theorem b1166 : Safe 5 7 11 1 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1167 : Safe 5 7 11 2 1 1 true true true false true true :=
  box 0 (by decide +kernel)
private theorem b1168 : Safe 5 7 11 2 1 2 true true true true true false :=
  box 0 (by decide +kernel)
private theorem b1169 : Safe 5 7 11 3 1 2 true true true false true false :=
  box 1 (by decide +kernel)
private theorem b1170 : Safe 5 7 11 2 1 2 true true true false true false :=
  spliti b1168 b1169
private theorem b1171 : Safe 5 7 11 2 1 1 true true true false true false :=
  splitk b1167 b1170
private theorem b1172 : Safe 5 7 11 2 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1173 : Safe 5 7 11 2 1 1 true true true false false false :=
  splitj b1171 b1172
private theorem b1174 : Safe 5 7 11 1 1 1 true true true false false false :=
  spliti b1166 b1173
private theorem b1175 : Safe 5 7 13 1 1 1 true true true true false false :=
  box 0 (by decide +kernel)
private theorem b1176 : Safe 5 7 13 2 1 1 true true true false true false :=
  box 0 (by decide +kernel)
private theorem b1177 : Safe 5 7 13 2 2 1 true true true true false true :=
  box 0 (by decide +kernel)
private theorem b1178 : Safe 5 7 13 2 2 2 true true true true false false :=
  box 1 (by decide +kernel)
private theorem b1179 : Safe 5 7 13 2 2 1 true true true true false false :=
  splitk b1177 b1178
private theorem b1180 : Safe 5 7 13 3 2 1 true true true false false false :=
  box 1 (by decide +kernel)
private theorem b1181 : Safe 5 7 13 2 2 1 true true true false false false :=
  spliti b1179 b1180
private theorem b1182 : Safe 5 7 13 2 1 1 true true true false false false :=
  splitj b1176 b1181
private theorem b1183 : Safe 5 7 13 1 1 1 true true true false false false :=
  spliti b1175 b1182
private theorem b1184 : Safe 5 7 17 1 1 1 true true false false false false :=
  box 0 (by decide +kernel)
private theorem b1185 : Safe 5 7 13 1 1 1 true true false false false false :=
  splitT 17 gap13 b1183 b1184
private theorem b1186 : Safe 5 7 11 1 1 1 true true false false false false :=
  splitT 13 gap11 b1174 b1185
private theorem b1187 : Safe 5 11 13 1 1 1 true false false false false false :=
  box 0 (by decide +kernel)
private theorem b1188 : Safe 5 7 11 1 1 1 true false false false false false :=
  splitQ 11 gap7 13 gap11 b1186 b1187
private theorem b1189 : Safe 7 11 13 1 1 1 false false false false false false :=
  box 0 (by decide +kernel)
private theorem b1190 : Safe 5 7 11 1 1 1 false false false false false false :=
  splitP 7 gap5 11 gap7 13 gap11 b1188 b1189
private theorem b1191 : Safe 3 5 7 1 1 1 false false false false false false :=
  splitP 5 gap3 7 gap5 11 gap7 b1165 b1190
private theorem b1192 : Safe 2 3 5 1 1 1 false false false false false false :=
  splitP 3 gap2 5 gap3 7 gap5 b264 b1191

theorem three_prime_sum (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (z : ℤ) :
    (∑ d ∈ (p^a*q^b*r^c).divisors, (1 : ℚ) / ((d : ℚ) + 1)) ≠ z := by
  have hpq := (Nat.coprime_primes hp hq).mpr pq.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have hqr := (Nat.coprime_primes hq hr).mpr qr.ne
  have h : Nat.Coprime (p^a*q^b) (r^c) := (hpr.pow _ _).mul_left (hqr.pow _ _)
  have h' : Nat.Coprime (p^a) (q^b) := hpq.pow _ _
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors,
    Finset.sum_product, Nat.divisors_mul, Finset.mul_def, Finset.sum_image h'.mul_injOn_divisors,
    Finset.sum_product, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.sum_divisors_prime_pow hq, Nat.sum_divisors_prime_pow hr, Nat.cast_mul, Nat.cast_pow]
  have hq3 := gap2 _ hq (lt_of_le_of_lt hp.two_le pq)
  have hr5 := gap3 _ hr (lt_of_le_of_lt hq3 qr)
  exact b1192 p q r a b c hp hq hr pq qr ⟨hp.two_le,.inl rfl⟩ ⟨hq3,.inl rfl⟩
    ⟨hr5,.inl rfl⟩ ⟨ha,.inl rfl⟩ ⟨hb,.inl rfl⟩ ⟨hc,.inl rfl⟩ z

end ThreePrimes

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R3_H2_R1.H1 :=
  ThreePrimes.three_prime_sum
