import OMAStatements.S_oeis_a202275

/-
Core of the proof from proofs/oeis-a202277.lean, PR #124010 by Alex Sieke (@asieke).
OEIS A202275 and A202277 are due to Jaroslav Krizek.
Original A202277 statement credit: @luciusacarr. A202275 statement credit: Sudharsan Rajendiran.
The new parts match the bounded Finset predicate for missing values and certify the exact
maximum, its indices, and strict negativity through the remaining finite range.
The finite computations use a divisor-sum table checked against the core implementation.
-/

namespace OMA.S_oeis_a202275

/- Classify the divisor sums outside the multiples of 6 or 8, then count the remaining possibilities by the square factor of an input. -/
namespace A202277Images

open ArithmeticFunction Finset

def sqShape (n : ℕ) : Prop := ∃ t : ℕ, n = t ^ 2 ∨ n = 2 * t ^ 2

lemma sqShape_mul {m n : ℕ} (hm : sqShape m) (hn : sqShape n) : sqShape (m*n) := by
  obtain ⟨a,ha|ha⟩ := hm <;> obtain ⟨b,hb|hb⟩ := hn
  · exact ⟨a*b, Or.inl (by rw [ha,hb]; ring)⟩
  · exact ⟨a*b, Or.inr (by rw [ha,hb]; ring)⟩
  · exact ⟨a*b, Or.inr (by rw [ha,hb]; ring)⟩
  · exact ⟨2*a*b, Or.inl (by rw [ha,hb]; ring)⟩

def onePrimeShape (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ∃ b, sqShape b ∧ n = p * b

lemma onePrimeShape_mul {m n : ℕ} (hm : sqShape m) (hn : onePrimeShape n) :
    onePrimeShape (m*n) := by
  obtain ⟨p,hp,hp1,b,hb,h⟩ := hn
  exact ⟨p,hp,hp1,m*b,sqShape_mul hm hb,by rw [h]; ring⟩

lemma geom_pair_dvd (p t : ℕ) : p+1 ∣ ∑ i ∈ range (2*t+2), p^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1)+2 = (2*t+2)+1+1 by omega, sum_range_succ, sum_range_succ]
    rw [add_assoc, pow_succ p (2*t+2), ← mul_one_add]
    exact dvd_add ih (by rw [add_comm 1]; exact dvd_mul_left _ _)

lemma sigma_shape (n : ℕ) :
    4 ∣ sigma 1 n ∨ sqShape n ∨ 2 ∣ sigma 1 n ∧ onePrimeShape n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p i hp =>
    obtain ⟨t,ht⟩ | ⟨t,ht⟩ := Nat.even_or_odd i
    · right; left
      exact ⟨p^t,Or.inl (by rw [ht, ← two_mul, Nat.mul_comm 2, pow_mul])⟩
    · have heq : i = 2*t+1 := by omega
      by_cases h2 : p = 2
      · right; left
        exact ⟨p^t, Or.inr (by rw [h2,heq,pow_succ,Nat.mul_comm 2 t,pow_mul]; ring)⟩
      obtain ⟨u, hu⟩ := hp.odd_of_ne_two h2
      have he : p+1 ∣ sigma 1 (p^i) := by
        rw [sigma_one_apply_prime_pow hp,heq]
        exact geom_pair_dvd p t
      by_cases h4 : p%4=1
      · right; right
        exact ⟨dvd_trans (by omega) he, p,hp,h4,(p^t)^2, ⟨p^t,Or.inl rfl⟩,
          by rw [heq,pow_succ,Nat.mul_comm 2 t,pow_mul]; ring⟩
      · left; exact dvd_trans (by omega) he
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    rcases ia with h|h|⟨ea,pa⟩
    · exact Or.inl (dvd_mul_of_dvd_left h _)
    · rcases ib with g|g|⟨eb,pb⟩
      · exact Or.inl (dvd_mul_of_dvd_right g _)
      · exact Or.inr (Or.inl (sqShape_mul h g))
      · exact Or.inr (Or.inr ⟨dvd_mul_of_dvd_right eb _,onePrimeShape_mul h pb⟩)
    · rcases ib with g|g|⟨eb,pb⟩
      · exact Or.inl (dvd_mul_of_dvd_right g _)
      · exact Or.inr (Or.inr ⟨dvd_mul_of_dvd_left ea _,mul_comm b a ▸ onePrimeShape_mul g pa⟩)
      · exact Or.inl (Nat.mul_dvd_mul ea eb)


def goodCore (r : ℕ) : Prop :=
  r % 12 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ r → p % 12 = 1

lemma goodCore_mul {a b : ℕ} (ha : goodCore a) (hb : goodCore b) : goodCore (a*b) := by
  refine ⟨by rw [Nat.mul_mod,ha.1,hb.1], ?_⟩
  intro p hp h
  rcases hp.dvd_mul.mp h with h|h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

def coreShape (eligible : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ t r : ℕ, eligible r ∧ n = t^2*r

lemma coreShape_sq {f : ℕ → Prop} {a b : ℕ} (h : coreShape f b) :
    coreShape f (a^2*b) := by
  obtain ⟨t,r,hr,hb⟩ := h
  exact ⟨a*t,r,hr,by rw [hb]; ring⟩

def singleCore (r : ℕ) : Prop := r.Prime ∧ (r=3 ∨ r%24=19)

lemma residual_core (n : ℕ) :
    3 ∣ sigma 1 n ∨ 8 ∣ sigma 1 n ∨ (∃ t : ℕ, n=t^2) ∨
    (2 ∣ sigma 1 n ∧ coreShape goodCore n) ∨ (4 ∣ sigma 1 n ∧ coreShape singleCore n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p i hp =>
    obtain ⟨t,ht⟩ | ⟨t,ht⟩ := Nat.even_or_odd i
    · exact Or.inr (Or.inr (Or.inl ⟨p^t,by rw [ht, ← two_mul, Nat.mul_comm 2, pow_mul]⟩))
    · have heq : i = 2*t+1 := by omega
      have hpow : p^i = (p^t)^2*p := by rw [heq,pow_succ,Nat.mul_comm 2 t,pow_mul]
      have he : p+1 ∣ sigma 1 (p^i) := by
        rw [sigma_one_apply_prime_pow hp,heq]
        exact geom_pair_dvd p t
      by_cases h3 : 3 ∣ p+1
      · exact Or.inl (dvd_trans h3 he)
      right
      by_cases h8 : 8 ∣ p+1
      · exact Or.inl (dvd_trans h8 he)
      right; right
      have h2 : p ≠ 2 := by rintro rfl; exact h3 (by decide)
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two h2
      have hdiv : 3 ∣ p → p = 3 := by
        intro e
        rcases (Nat.dvd_prime hp).mp e with he|he <;> omega
      by_cases h : p%12 = 1
      · left
        refine ⟨dvd_trans (by omega) he,p^t,p,⟨h,?_⟩,hpow⟩
        intro q hq hd
        rcases (Nat.dvd_prime hp).mp hd with e|e
        · exact (hq.ne_one e).elim
        · simpa [e]
      · right
        by_cases hd : 3∣p
        · have he3 := hdiv hd
          exact ⟨dvd_trans (by omega) he,p^t,p,⟨hp,Or.inl he3⟩,hpow⟩
        · have h19 : p%24=19 := by
            have w₂ := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)
            have w₃ := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)
            have w₈ := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)
            have w₁₂ := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)
            have hp24 := Nat.mod_lt p (by decide : 0<24)
            interval_cases e : p%24 <;> simp at w₂ w₃ w₈ w₁₂ <;> omega
          have w₄ := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)
          rw [h19] at w₄
          exact ⟨dvd_trans (by omega) he,p^t,p,⟨hp,Or.inr h19⟩,hpow⟩
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    rcases ia with da|da|⟨t,et⟩|⟨da,ca⟩|⟨da,ca⟩
    · exact Or.inl (dvd_mul_of_dvd_left da _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_left da _))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · exact Or.inr (Or.inr (Or.inl ⟨t*s,by rw [et,es]; ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dvd_mul_of_dvd_right db _,et ▸ coreShape_sq cb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dvd_mul_of_dvd_right db _,et ▸ coreShape_sq cb⟩)))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · right; right; right; left
        exact ⟨dvd_mul_of_dvd_left da _,by rw [es,mul_comm a]; exact coreShape_sq ca⟩
      · obtain ⟨t,r,hr,et⟩ := ca
        obtain ⟨s,k,hk,es⟩ := cb
        right; right; right; left
        exact ⟨dvd_mul_of_dvd_left da _,t*s,r*k,goodCore_mul hr hk,by rw [et,es]; ring⟩
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da db))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · right; right; right; right
        exact ⟨dvd_mul_of_dvd_left da _,by rw [es,mul_comm a]; exact coreShape_sq ca⟩
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da db))
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da (dvd_trans (by decide : 2∣4) db)))


def rough (Z : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun r => (r%24=1 ∨ r%24=13 ∨ r%24=19) ∧ ∀ p ∈ Z, ¬ p ∣ r

def candidates (Z : Finset ℕ) (x : ℕ) : Finset ℕ :=
  rough Z x ∪ insert 3 (Z.filter (fun p => p%24=19))

def boundedCandidates (Z : Finset ℕ) (x : ℕ) : Finset ℕ := candidates Z x ∩ Icc 1 x

lemma core_residue {r : ℕ} (h : goodCore r ∨ singleCore r) :
    r=3 ∨ r%24=1 ∨ r%24=13 ∨ r%24=19 := by
  rcases h with h|⟨hp,e|e⟩
  · have h₁ := h.1
    have h₂ := Nat.mod_mod_of_dvd r (by decide : 12 ∣ 24)
    have h₃ := Nat.mod_lt r (by decide : 0<24)
    omega
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inr e))

lemma mem_candidates {Z : Finset ℕ} (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    {x r : ℕ} (hr : 0 < r) (hrx : r ≤ x) (h : goodCore r ∨ singleCore r) :
    r ∈ boundedCandidates Z x := by
  apply mem_inter.mpr
  refine ⟨?_,mem_Icc.mpr ⟨hr,hrx⟩⟩
  by_cases h3 : r=3
  · exact mem_union_right _ (mem_insert.mpr (Or.inl h3))
  have hres := (core_residue h).resolve_left h3
  by_cases hfree : ∀ p ∈ Z, ¬ p ∣ r
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hrx⟩,hres,hfree⟩)
  push Not at hfree
  obtain ⟨q,hq,hqr⟩ := hfree
  obtain ⟨hqp,hq12⟩ := hZ q hq
  rcases h with h|⟨h,e|e⟩
  · exact (hq12 (h.2 q hqp hqr)).elim
  · contradiction
  · have eq : q = r := ((Nat.dvd_prime h).mp hqr).resolve_left hqp.ne_one
    exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨eq ▸ hq,e⟩)))

lemma scaled_sigma (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    b * sigma 1 a ≤ sigma 1 (a*b) := by
  have sub : a.divisors.image (fun d => b*d) ⊆ (a*b).divisors := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    apply Nat.mem_divisors.mpr
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact ⟨by rw [mul_comm a]; exact Nat.mul_dvd_mul_left _ hdvd,Nat.mul_ne_zero ha.ne' hb.ne'⟩
  rw [sigma_one_apply,sigma_one_apply,Finset.mul_sum]
  calc
    _ = ∑ d ∈ a.divisors.image (fun i => b*i), d := by
      rw [sum_image]
      exact fun i hi j hj eq => Nat.eq_of_mul_eq_mul_left hb eq
    _ ≤ _ := sum_le_sum_of_subset sub

lemma self_le_sigma (n : ℕ) (h : 0<n) : n ≤ sigma 1 n := by
  simpa using scaled_sigma 1 n (by decide) h

def values (m : ℕ) : Finset ℕ := (Icc 1 m).image (sigma 1) ∩ Icc 1 m

lemma values_complement (m : ℕ) :
    (values m).card + countNonSigma m = m := by
  classical
  have heq : ((Icc 1 m).filter (fun k => k ∉ (Icc 1 k).image (sigma 1))) =
      Icc 1 m \ values m := by
    ext k
    simp only [mem_filter, mem_sdiff]
    apply and_congr_right
    intro hk
    apply not_congr
    simp only [values, mem_inter, hk, and_true, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx, hxk⟩, e⟩
      exact ⟨x, ⟨hx, hxk.trans (mem_Icc.mp hk).2⟩, e⟩
    · rintro ⟨x, ⟨hx, _⟩, e⟩
      exact ⟨x, ⟨hx, e ▸ self_le_sigma x hx⟩, e⟩
  unfold countNonSigma
  rw [heq, add_comm, card_sdiff_add_card_eq_card (show values m ⊆ Icc 1 m from inter_subset_right)]
  simp

def residueCover (x q : ℕ) (res : Finset ℕ) : Finset ℕ :=
  ((range (x/q+1)).product res).image (fun p => q*p.1 + p.2)

lemma mem_residueCover {r x q : ℕ} {res : Finset ℕ} (hr : r≤x) (h : r%q∈res) :
    r∈residueCover x q res := by
  exact mem_image.mpr ⟨(r/q,r%q), mem_product.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hr)),h⟩,Nat.div_add_mod r q⟩

lemma card_residueCover (x q : ℕ) (res : Finset ℕ) :
    (residueCover x q res).card ≤ (x/q+1)*res.card := by
  simpa [residueCover] using (Finset.card_image_le (s := (range (x/q+1)).product res)
    (f := fun p => q*p.1+p.2))

def baseCover (m : ℕ) : Finset ℕ := residueCover m 24 {0,6,8,12,16,18}

lemma base_mem {k m : ℕ} (h : 6∣k ∨ 8∣k) (hm : k ≤ m) : k∈baseCover m := by
  apply mem_residueCover hm
  have h6 := Nat.mod_mod_of_dvd k (by decide : 6∣24)
  have h8 := Nat.mod_mod_of_dvd k (by decide : 8∣24)
  have hk := Nat.mod_lt k (by decide : 0<24)
  interval_cases e : k%24 <;> simp at * <;> omega

def loose (x : ℕ) := insert 3 (residueCover x 24 {1,13,19})

lemma mem_loose {x r : ℕ} (h : goodCore r ∨ singleCore r) (hrx : r≤x) : r∈loose x := by
  rcases core_residue h with e|e|e|e
  · exact mem_insert.mpr (Or.inl e)
  all_goals exact mem_insert.mpr (Or.inr (mem_residueCover hrx (by simp [e])))

lemma card_loose (x : ℕ) : (loose x).card ≤ 3*(x/24)+4 := by
  have h₁ := card_insert_le 3 (residueCover x 24 {1,13,19})
  have h₂ := card_residueCover x 24 {1,13,19}
  simp at h₂
  unfold loose
  omega


lemma goodCore_one : goodCore 1 := by
  refine ⟨rfl,fun p hp hd => ?_⟩
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

lemma sq_as_core {n : ℕ} {t : ℕ} (e : n=t^2) :
    coreShape (fun r => goodCore r ∨ singleCore r) n :=
  ⟨t,1,Or.inl goodCore_one,by simpa using e⟩

lemma sigma_cover_form (n : ℕ) :
    (6 ∣ sigma 1 n ∨ 8 ∣ sigma 1 n) ∨
    (∃ t : ℕ, n=2*t^2) ∨ coreShape (fun r => goodCore r ∨ singleCore r) n := by
  by_cases even : 2 ∣ sigma 1 n
  · rcases residual_core n with h|h|⟨t,e⟩|⟨_,t,r,h,e⟩|⟨_,t,r,h,e⟩
    · exact Or.inl (Or.inl ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd even h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (sq_as_core e))
    · exact Or.inr (Or.inr ⟨t,r,Or.inl h,e⟩)
    · exact Or.inr (Or.inr ⟨t,r,Or.inr h,e⟩)
  · rcases sigma_shape n with h|⟨t,e|e⟩|⟨h,_⟩
    · exact (even (dvd_trans (by decide : 2∣4) h)).elim
    · exact Or.inr (Or.inr (sq_as_core e))
    · exact Or.inr (Or.inl ⟨t,e⟩)
    · contradiction

def baseHoles (E : ℕ) : Finset ℕ :=
  ((Icc 1 E).filter (fun y => 6∣y ∨ 8∣y)) \ values E

lemma values_down {k m E : ℕ} (hk : k∈values m) (hle : k≤E) : k∈values E := by
  obtain ⟨hi,h⟩ := mem_inter.mp hk
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  have hn₁ := (mem_Icc.mp hn).1
  exact mem_inter.mpr ⟨mem_image.mpr ⟨n,mem_Icc.mpr
    ⟨hn₁,(self_le_sigma _ hn₁).trans hle⟩,rfl⟩,mem_Icc.mpr ⟨(mem_Icc.mp h).1,hle⟩⟩

lemma holes_disjoint (m E : ℕ) : Disjoint (values m) (baseHoles E) := by
  apply disjoint_left.mpr
  intro k hk h
  obtain ⟨hi,hn⟩ := mem_sdiff.mp h
  exact hn (values_down hk (mem_Icc.mp (mem_filter.mp hi).1).2)

lemma holes_base {m E : ℕ} (hE : E ≤ m) : baseHoles E ⊆ baseCover m := by
  intro k hk
  obtain ⟨hi,hn⟩ := mem_filter.mp (mem_sdiff.mp hk).1
  exact base_mem hn ((mem_Icc.mp hi).2.trans hE)

lemma values_le_rows (m E : ℕ) (hE : E ≤ m) (A : ℕ → Finset ℕ)
    (hA : ∀ t r : ℕ, 0<t → 0<r → r*sigma 1 (t^2) ≤ m →
      goodCore r ∨ singleCore r → r∈A t) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt + ∑ t ∈ Icc 1 m.sqrt, (A t).card := by
  let sqs := (Icc 1 (m/2).sqrt).image (fun t => sigma 1 (2*t^2))
  let src := Icc 1 m.sqrt
  let row (t : ℕ) := (A t).image (fun r => sigma 1 (t^2*r))
  have hsub : values m ⊆ baseCover m ∪ sqs ∪ src.biUnion row := by
    intro k hk
    obtain ⟨hi,hk⟩ := mem_inter.mp hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hkm := (mem_Icc.mp hk).2
    rcases sigma_cover_form n with hb|⟨t,e⟩|⟨t,r,hr,e⟩
    · exact mem_union_left _ (mem_union_left _ (base_mem hb hkm))
    · apply mem_union_left; apply mem_union_right
      refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,by rw [e]⟩
      · by_contra! ht; have : t=0 := by omega
        simp [this] at e; omega
      · apply Nat.le_sqrt'.mpr
        apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
        omega
    · have ht : 0<t := by
        by_contra! ht; have : t=0 := by omega
        simp [this] at e; omega
      have hpos : 0<r := by
        by_contra! hz; have : r=0 := by omega
        simp [this] at e; omega
      have ht2 : t^2 ≤ n := by
        rw [e]
        exact Nat.le_mul_of_pos_right _ hpos
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨t,mem_Icc.mpr ⟨ht,Nat.le_sqrt'.mpr (ht2.trans hn₂)⟩,?_⟩
      apply mem_image.mpr
      refine ⟨r,hA t r ht hpos ?_ hr,by rw [e]⟩
      exact (scaled_sigma (t^2) r (by positivity) hpos).trans (e ▸ hkm)
  have hb : (baseCover m).card ≤ 6*(m/24+1) := by
    simpa [baseCover,mul_comm] using card_residueCover m 24 {0,6,8,12,16,18}
  have hs : sqs.card ≤ (m/2).sqrt := by
    simpa [sqs] using (card_image_le (s := Icc 1 (m/2).sqrt) (f := fun t => sigma 1 (2*t^2)))
  have hr : (src.biUnion row).card ≤ ∑ t ∈ src, (A t).card := by
    exact card_biUnion_le.trans (sum_le_sum fun t ht => card_image_le)
  have hsub₂ : values m ∪ baseHoles E ⊆ baseCover m ∪ sqs ∪ src.biUnion row := by
    apply union_subset hsub
    intro k hk
    exact mem_union_left _ (mem_union_left _ (holes_base hE hk))
  rw [← card_union_of_disjoint (holes_disjoint m E)]
  exact (card_le_card hsub₂).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hb hs)) hr

lemma values_bound_full (m E : ℕ) (hE : E ≤ m) (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt +
      ∑ t ∈ Icc 1 m.sqrt, (boundedCandidates Z (m / sigma 1 (t^2))).card := by
  apply values_le_rows m E hE
  intro t r ht hr hle h
  exact mem_candidates hZ hr
    ((Nat.le_div_iff_mul_le ((by positivity : 0<t^2).trans_le (self_le_sigma _ (by positivity)))).mpr hle) h

lemma values_bound_split (m T E : ℕ) (hE : E ≤ m) (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt +
      (∑ t ∈ Icc 1 T, (boundedCandidates Z (m / sigma 1 (t^2))).card) +
      ∑ t ∈ Icc (T+1) m.sqrt, (3*(m / t^2 / 24)+4) := by
  let A (t : ℕ) := if t≤T then boundedCandidates Z (m/sigma 1 (t^2)) else loose (m/t^2)
  have hrows := values_le_rows m E hE A (by
    intro t r ht hr hle h
    have ht2 : 0<t^2 := by positivity
    have hd := self_le_sigma _ ht2
    dsimp only [A]
    split
    · exact mem_candidates hZ hr ((Nat.le_div_iff_mul_le (ht2.trans_le hd)).mpr hle) h
    · exact mem_loose h ((Nat.le_div_iff_mul_le ht2).mpr ((Nat.mul_le_mul_left _ hd).trans hle)))
  rw [add_assoc]
  apply hrows.trans
  apply Nat.add_le_add_left
  let s := Icc 1 m.sqrt
  change ∑ t ∈ s, (A t).card ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun t => t≤T)]
  apply Nat.add_le_add
  · calc
      _ = ∑ t ∈ s.filter (fun t => t≤T), (boundedCandidates Z (m/sigma 1 (t^2))).card := by
        apply sum_congr rfl
        intro t ht
        simp [A,(mem_filter.mp ht).2]
      _ ≤ _ := sum_le_sum_of_subset (fun t ht => mem_Icc.mpr
          ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
  · calc
      _ ≤ ∑ t ∈ s.filter (fun t => ¬t≤T), (3*(m/t^2/24)+4) := by
        apply sum_le_sum
        intro t ht
        simpa [A,(mem_filter.mp ht).2] using card_loose (m/t^2)
      _ ≤ _ := sum_le_sum_of_subset (fun t ht => mem_Icc.mpr
          ⟨by have h := (mem_filter.mp ht).2; omega,(mem_Icc.mp (mem_filter.mp ht).1).2⟩)


lemma recip_square_tail_aux (T k : ℕ) (hT : 0<T) :
    (∑ t ∈ Icc (T+1) (T+k), (1 : ℚ)/(t:ℚ)^2) ≤ 1/(T:ℚ)-1/((T:ℚ)+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T+(k+1) = (T+k)+1 by omega,sum_Icc_succ_top (by omega)]
    push_cast
    have h : 0 < (T:ℚ)+k := by positivity
    have hs : 0 < (T:ℚ)+k+1 := by linarith
    have hd : 1/((T:ℚ)+k+1)^2 ≤ 1/((T:ℚ)+k)-1/((T:ℚ)+k+1) := by
      field_simp
      nlinarith
    rw [← add_assoc (T:ℚ) (k:ℚ) 1]
    linarith

lemma recip_square_tail (T s : ℕ) (hT : 0<T) :
    (∑ t ∈ Icc (T+1) s, (1 : ℚ)/(t:ℚ)^2) ≤ 1/(T:ℚ) := by
  by_cases h : s<T
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  exact (recip_square_tail_aux T k hT).trans (sub_le_self _ (by positivity))

lemma row_tail (m T : ℕ) (hT : 0<T) :
    ((∑ t ∈ Icc (T+1) m.sqrt, (3*(m/t^2/24)+4) : ℕ) : ℚ) ≤
      m/(8*(T:ℚ)) + 4*m.sqrt := by
  push_cast
  calc
    _ ≤ ∑ t ∈ Icc (T+1) m.sqrt, ((m:ℚ)/8*(1/(t:ℚ)^2)+4) := by
      apply sum_le_sum
      intro t ht
      have hdiv := @Nat.cast_div_le ℚ _ _ _ m (t^2*24)
      rw [Nat.div_div_eq_div_mul]
      push_cast at hdiv
      have hh := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0≤(3:ℚ))
      apply add_le_add_left
      convert hh using 1; ring
    _ = (m:ℚ)/8*(∑ t ∈ Icc (T+1) m.sqrt, 1/(t:ℚ)^2) +
        (#(Icc (T+1) m.sqrt):ℚ)*4 := by rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ (m:ℚ)/8*(1/(T:ℚ)) + (m.sqrt:ℚ)*4 := by
      apply add_le_add (mul_le_mul_of_nonneg_left (recip_square_tail T m.sqrt hT) (by positivity))
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show #(Icc (T+1) m.sqrt) ≤ m.sqrt by simp)
    _ = _ := by ring

def sqDen (n : ℕ) : ℕ :=
  if n=0 then 0 else
  ∏ p ∈ n.primeFactors, ∑ i ∈ range (2*n.primeFactorsList.count p+1), p^i

lemma sqDen_eq (n : ℕ) : sqDen n = sigma 1 (n^2) := by
  by_cases h : n=0
  · simp [sqDen,h]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 h)]
  simp [sqDen,h,Nat.factorization_pow,Nat.primeFactors_pow]

end A202277Images

/- Bound the number of inputs using truncated small-prime valuations. The divisors of the extracted small-prime part give a lower bound for the divisor sum of the input. -/
namespace PreimageEstimate

open Finset

def layer (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a * f n
  | k + 1, a, n =>
    if p ∣ n then layer p f k (p*a+1) (n/p) else a * f n

def seriesValue (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => p * seriesValue p j + 1

lemma seriesValue_eq {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    seriesValue p j = ArithmeticFunction.sigma 1 (p^j) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp [seriesValue]
  | succ j ih =>
    rw [seriesValue, ih, Finset.mul_sum, Finset.sum_range_succ' (fun k => p^k) (j+1)]
    simp [pow_succ, Nat.mul_comm]

lemma layer_factor (p j k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∃ i ≤ k, ∃ t, n = p^i * t ∧
      layer p f k (seriesValue p j) n = seriesValue p (j+i) * f t := by
  induction k generalizing j n with
  | zero => exact ⟨0, le_rfl, n, by simp, by simp [layer]⟩
  | succ k ih =>
    by_cases h : p ∣ n
    · obtain ⟨i, hi, t, ht, hv⟩ := ih (j+1) (n/p)
      refine ⟨i+1, by omega, t, ?_, ?_⟩
      · calc
          n = p*(n/p) := (Nat.mul_div_cancel' h).symm
          _ = p^(i+1)*t := by rw [ht, pow_succ']; ac_rfl
      · simpa [layer, h, seriesValue, Nat.add_assoc, Nat.add_comm 1 i] using hv
    · exact ⟨0, Nat.zero_le _, n, by simp, by simp [layer,h]⟩

structure Represents (M : ℕ) (f : ℕ → ℕ) : Prop where
  splitDiv : ∀ n, ∃ d t, d ∣ M ∧ n = d*t ∧ f n = t * ArithmeticFunction.sigma 1 d
  scaled : ∀ r, r.Coprime M → ∀ n, f (r*n) = r*f n
  grows : ∀ n, n ≤ f n

lemma layer_grows {p : ℕ} {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (k a n : ℕ) : a*n ≤ layer p f k a n := by
  induction k generalizing a n with
  | zero => exact Nat.mul_le_mul_left a (hf n)
  | succ k ih =>
    by_cases h : p ∣ n
    · rw [layer, if_pos h]
      calc
        a*n = a*(p*(n/p)) := by rw [Nat.mul_div_cancel' h]
        _ ≤ (p*a+1)*(n/p) := by rw [← Nat.mul_assoc, Nat.mul_comm a p]; gcongr; omega
        _ ≤ _ := ih _ _
    · simpa [layer,h] using Nat.mul_le_mul_left a (hf n)

lemma layer_scaled {p r : ℕ} (hr : r.Coprime p) (f : ℕ → ℕ)
    (hf : ∀ n, f (r*n) = r*f n) (k a n : ℕ) :
    layer p f k a (r*n) = r*layer p f k a n := by
  induction k generalizing a n with
  | zero => simp only [layer, hf]; ac_rfl
  | succ k ih =>
    have hiff : p ∣ r*n ↔ p ∣ n := ⟨hr.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h r⟩
    by_cases h : p ∣ n
    · simp only [layer, if_pos h, if_pos (hiff.mpr h)]
      rw [Nat.mul_div_assoc r h, ih]
    · simp only [layer, if_neg h, if_neg (fun q => h (hiff.mp q)), hf]
      ac_rfl

lemma base_rep : Represents 1 id where
  splitDiv n := ⟨1,n,by simp,by simp,by simp [ArithmeticFunction.sigma_one]⟩
  scaled _ _ _ := rfl
  grows _ := le_rfl

lemma layer_rep {M p : ℕ} {f : ℕ → ℕ} (h : Represents M f)
    (hp : p.Prime) (hcop : p.Coprime M) (k : ℕ) :
    Represents (p^k*M) (layer p f k 1) where
  splitDiv n := by
    obtain ⟨i,hi,t,ht,hv⟩ := layer_factor p 0 k f n
    obtain ⟨d,u,hd,hu,hf⟩ := h.splitDiv t
    refine ⟨p^i*d,u,Nat.mul_dvd_mul (pow_dvd_pow _ hi) hd,?_,?_⟩
    · rw [ht, hu]; ac_rfl
    · change layer p f k (seriesValue p 0) n = _
      rw [hv, Nat.zero_add, seriesValue_eq hp, hf,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((hcop.coprime_dvd_right hd).pow_left i)]
      ac_rfl
  scaled r hr n := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k; simpa [layer] using h.scaled r (by simpa using hr) n
    · have ⟨hl,hm⟩ := Nat.coprime_mul_iff_right.mp hr
      apply layer_scaled _ f (h.scaled r hm)
      exact hl.coprime_dvd_right (dvd_pow_self _ hk.ne')
  grows n := by simpa only [one_mul] using layer_grows h.grows k 1 n

lemma scaled_sigma {d t : ℕ} (hd : 0 < d) (ht : 0 < t) :
    t * ArithmeticFunction.sigma 1 d ≤ ArithmeticFunction.sigma 1 (d*t) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  calc
    _ = ∑ y ∈ d.divisors.image (t*·), y := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact Nat.mem_divisors.mpr ⟨by rw [Nat.mul_comm d t]; exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hb).1,
        Nat.mul_ne_zero hd.ne' ht.ne'⟩)

lemma rep_sigma {M : ℕ} {f : ℕ → ℕ} (h : Represents M f) {n : ℕ} (hn : 0 < n) :
    f n ≤ ArithmeticFunction.sigma 1 n := by
  obtain ⟨d,t,_,he,hf⟩ := h.splitDiv n
  rw [hf,he]
  apply scaled_sigma <;> by_contra! hzero <;> simp_all

def cut (f : ℕ → ℕ) (m z : ℕ) : Finset ℕ :=
  (Icc 1 m).filter (fun n => z*f n ≤ m)

lemma mem_cut {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) {m z n : ℕ} (hz : 0 < z) :
    n ∈ cut f m z ↔ 0 < n ∧ z*f n ≤ m := by
  simp only [cut, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · omega
  · rintro ⟨hn, h⟩
    refine ⟨⟨hn, le_trans (hf n) (.trans ?_ h)⟩, h⟩
    exact Nat.le_mul_of_pos_left _ hz

lemma cut_mul (f : ℕ → ℕ) (m a z : ℕ) :
    cut (fun n => a*f n) m z = cut f m (z*a) := by
  simp only [cut, Nat.mul_assoc]

lemma card_split {p : ℕ} (hp : 0 < p) {f g h : ℕ → ℕ}
    (hf : ∀ n, n ≤ f n) (hg : ∀ n, n ≤ g n) (hh : ∀ n, n ≤ h n)
    (hd : ∀ n, f (p*n) = g n) (hu : ∀ n, ¬p ∣ n → f n = h n)
    (m z : ℕ) (hz : 0 < z) :
    (cut f m z).card = ((cut h m z).filter (fun n => ¬p ∣ n)).card + (cut g m z).card := by
  have he : cut f m z =
      (cut h m z).filter (fun n => ¬p ∣ n) ∪ (cut g m z).image (p*·) := by
    ext n
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_image,
      mem_cut hf hz,mem_cut hh hz, mem_cut hg hz]
    constructor
    · rintro ⟨hn,hv⟩
      by_cases hdv : p ∣ n
      · obtain ⟨t,rfl⟩ := hdv
        exact Or.inr ⟨t, ⟨(by by_contra! hz; simp_all), hd t ▸ hv⟩,rfl⟩
      · exact Or.inl ⟨⟨hn, hu n hdv ▸ hv⟩,hdv⟩
    · rintro (⟨⟨hn,hv⟩,hdv⟩ | ⟨t,⟨ht,hv⟩,rfl⟩)
      · exact ⟨hn, hu n hdv ▸ hv⟩
      · exact ⟨Nat.mul_pos hp ht, hd t ▸ hv⟩
  rw [he, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · exact fun _ _ q => Nat.eq_of_mul_eq_mul_left hp q
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2 (dvd_mul_right p t)

lemma grows_scale {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) {a : ℕ} (ha : 0 < a) :
    ∀ n, n ≤ a*f n := fun n => (hf n).trans (Nat.le_mul_of_pos_left _ ha)

lemma grows_layer {p : ℕ} {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) (k : ℕ)
    {a : ℕ} (ha : 0 < a) : ∀ n, n ≤ layer p f k a n := fun n =>
  (Nat.le_mul_of_pos_left _ ha).trans (layer_grows hf k a n)

lemma layer_recurrence {p : ℕ} (hp : 0 < p) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (hs : ∀ n, f (p*n) = p*f n) (k m z a : ℕ) (hz : 0 < z) (ha : 0 < a) :
    (cut (layer p f (k+1) a) m z).card + (cut f m (z*(a*p))).card =
    (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card := by
  have h₁ := card_split hp (grows_layer (p := p) hf (k+1) ha)
    (grows_layer (p := p) hf k (Nat.succ_pos (p*a))) (grows_scale hf ha)
    (fun n => by simp [layer,Nat.mul_div_cancel_left _ hp])
    (fun n ht => by simp [layer,ht]) m z hz
  have h₂ := card_split hp (grows_scale hf ha) (grows_scale hf (Nat.mul_pos ha hp))
    (grows_scale hf ha) (fun n => by rw [hs]; simp only [Nat.mul_assoc])
    (fun _ _ => rfl) m z hz
  simp only [cut_mul] at h₁ h₂
  simp only [Nat.succ_eq_add_one] at h₁
  omega

def deviation (f : ℕ → ℕ) (c : ℚ) (m z : ℕ) : ℚ :=
  2*((cut f m z).card - c*m/z)+1

def Controlled (f : ℕ → ℕ) (c e : ℚ) : Prop :=
  ∀ m z : ℕ, 0 < z → |deviation f c m z| ≤ e

lemma base_control : Controlled id 1 1 := by
  intro m z hz
  have he : cut id m z = Icc 1 (m/z) := by
    ext n
    rw [mem_cut (f := id) (fun _ => le_rfl) hz, Finset.mem_Icc, Nat.le_div_iff_mul_le hz]
    simp [Nat.mul_comm]
    omega
  have hu : (((m/z : ℕ) : ℚ) * z) ≤ m := by exact_mod_cast Nat.div_mul_le_self m z
  have hl : (m : ℚ) < (((m/z : ℕ) : ℚ)+1)*z := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self (m/z))
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  have hu' := (le_div_iff₀ hz').mpr hu
  have hl' := (div_lt_iff₀ hz').mpr hl
  rw [deviation, he, Nat.card_Icc]
  simp only [Nat.add_sub_cancel,one_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def coefficient (p : ℕ) : ℕ → ℕ → ℚ
  | 0,a => 1/(a : ℚ)
  | k+1,a => 1/(a : ℚ) - 1/((a : ℚ)*p) + coefficient p k (p*a+1)

lemma layer_control {p : ℕ} (hp : 0 < p) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (hs : ∀ n, f (p*n) = p*f n) {c e : ℚ} (h : Controlled f c e)
    (k a : ℕ) (ha : 0 < a) :
    Controlled (layer p f k a) (c*coefficient p k a) ((2*(k : ℚ)+1)*e) := by
  induction k generalizing a with
  | zero =>
    intro m z hz
    have h₀ := h m (z*a) (Nat.mul_pos hz ha)
    unfold deviation at *
    change |2*((cut (fun n => a*f n) m z).card - (c*(1/a))*m/z)+1| ≤ _
    rw [cut_mul]
    push_cast at h₀ ⊢
    rw [show c*(1/(a:ℚ))*(m:ℚ)/(z:ℚ) = c*m/((z:ℚ)*a) by ring]
    simpa using h₀
  | succ k ih =>
    intro m z hz
    have hr : (((cut (layer p f (k+1) a) m z).card : ℚ) +
        (cut f m (z*(a*p))).card) =
        (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card := by
      exact_mod_cast layer_recurrence hp hf hs k m z a hz ha
    have hi := ih (p*a+1) (Nat.succ_pos _) m z hz
    have h₁ := h m (z*a) (Nat.mul_pos hz ha)
    have h₂ := h m (z*(a*p)) (Nat.mul_pos hz (Nat.mul_pos ha hp))
    have hd : deviation (layer p f (k+1) a) (c*coefficient p (k+1) a) m z =
        deviation f c m (z*a) - deviation f c m (z*(a*p)) +
        deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z := by
      simp only [deviation,coefficient,Nat.cast_mul]
      rw [show ((cut (layer p f (k+1) a) m z).card : ℚ) =
        (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card -
        (cut f m (z*(a*p))).card by linarith]
      ring
    rw [hd]
    calc
      _ ≤ |deviation f c m (z*a) - deviation f c m (z*(a*p))| +
          |deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z| :=
        abs_add_le _ _
      _ ≤ (|deviation f c m (z*a)| + |deviation f c m (z*(a*p))|) +
          |deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z| := by
        gcongr
        exact abs_sub _ _
      _ ≤ (e+e) + ((2*(k : ℚ)+1)*e) := add_le_add (add_le_add h₁ h₂) hi
      _ = _ := by push_cast; ring

def modulus : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::l => p^k * modulus l

def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::l => decide (p.Prime ∧ p.Coprime (modulus l)) && valid l

def cost : List (ℕ × ℕ) → ℕ → ℕ
  | [] => id
  | (p,k)::l => layer p (cost l) k 1

def slope : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (p,k)::l => slope l * coefficient p k 1

def errorBound : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (_,k)::l => (2*(k : ℚ)+1) * errorBound l

lemma cap_correct (l : List (ℕ × ℕ)) (hv : valid l = true) :
    Represents (modulus l) (cost l) ∧ Controlled (cost l) (slope l) (errorBound l) := by
  induction l with
  | nil => exact ⟨base_rep,base_control⟩
  | cons pk l ih =>
    rcases pk with ⟨p,k⟩
    simp only [valid, Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,hm⟩,hl⟩ := hv
    obtain ⟨hr,hc⟩ := ih hl
    exact ⟨layer_rep hr hp hm k,layer_control hp.pos hr.grows (hr.scaled p hm) hc k 1 Nat.one_pos⟩

lemma cap_upper (l : List (ℕ × ℕ)) (hv : valid l = true) (m : ℕ) :
    (countSigmaLe m : ℚ) ≤ slope l*m + (errorBound l-1)/2 := by
  obtain ⟨hr,hc⟩ := cap_correct l hv
  have hc' := (abs_le.mp (hc m 1 Nat.one_pos)).2
  simp only [deviation,Nat.cast_one,div_one] at hc'
  have hs : ((Icc 1 m).filter (fun n => ArithmeticFunction.sigma 1 n ≤ m)) ⊆
      cut (cost l) m 1 := by
    intro n hn
    obtain ⟨hn,hs⟩ := Finset.mem_filter.mp hn
    apply (mem_cut hr.grows Nat.one_pos).mpr
    have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
    exact ⟨hpos, by simpa only [one_mul] using (rep_sigma hr hpos).trans hs⟩
  have hcard : (countSigmaLe m : ℚ) ≤ (cut (cost l) m 1).card := by
    exact_mod_cast Finset.card_le_card hs
  linarith

lemma integral_upper (l : List (ℕ × ℕ)) (hv : valid l = true)
    (A B E : ℕ) (hB : 0 < B)
    (hc : slope l ≤ (A : ℚ)/B) (he : (errorBound l-1)/2 ≤ (E : ℚ))
    (m : ℕ) : B*countSigmaLe m ≤ A*m + B*E := by
  have hs := cap_upper l hv m
  have hq : (0 : ℚ) < B := by exact_mod_cast hB
  have hb : (countSigmaLe m : ℚ) ≤ (A : ℚ)/B*m + E :=
    hs.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) he)
  have ha := mul_le_mul_of_nonneg_left hb hq.le
  rw [mul_add, ← mul_assoc, show (B : ℚ)*(A/B) = A by field_simp] at ha
  exact_mod_cast ha

lemma upper_large (m : ℕ) :
    1000000*countSigmaLe m ≤ 681801*m + 15592000000 := by
  apply integral_upper [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)] (by decide +kernel)
    681801 1000000 15592 (by decide) (by decide +kernel) (by decide +kernel)

end PreimageEstimate

/- Compute the initial segment exactly. Multiplicities and distinct values contribute separately to the equality test. -/
namespace FiniteSigma

def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | t+1, k =>
    if n < k*k then n else if n % k = 0 then k else trial n t (k+2)

lemma trial_eq (n t k : ℕ) (hk : 2 ≤ k) (ht : n < t+k) :
    trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero =>
    rw [trial, Nat.minFacAux]
    have : n < k*k := by nlinarith
    simp [this]
  | succ t ih =>
    rw [trial, Nat.minFacAux]
    by_cases h : n < k*k
    · simp [h]
    · simp only [h, if_false, Nat.dvd_iff_mod_eq_zero]
      split
      · rfl
      · apply ih <;> omega

def wheelGate : ℕ := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000

lemma gate_factor : wheelGate = Nat.factorial 181 := by decide +kernel

lemma gate_prime {n : ℕ} (hpos : 1 < n) (hb : n ≤ 32768) (hc : n.gcd wheelGate = 1) : n.Prime := by
  have hv : 181 < n.minFac :=
    (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp (by simpa [Nat.Coprime, ← gate_factor] using hc)
  by_contra hn
  have ht := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hl := Nat.mul_self_le_mul_self (by omega : 182 ≤ n.minFac)
  nlinarith

def factorBase (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else
  if n ≤ 32768 ∧ n.gcd wheelGate = 1 then n else trial n n 3

lemma factorBase_eq (n : ℕ) : factorBase n = n.minFac := by
  by_cases hh : n % 2 = 0
  · simp [factorBase, Nat.minFac, Nat.dvd_iff_mod_eq_zero, hh]
  by_cases hc : n ≤ 32768 ∧ n.gcd wheelGate = 1
  · rw [factorBase, if_neg hh, if_pos hc]
    by_cases hp : 1 < n
    · exact (gate_prime hp hc.1 hc.2).minFac_eq.symm
    · interval_cases n <;> simp_all
  · simp [factorBase, Nat.minFac, Nat.dvd_iff_mod_eq_zero, hh,hc,trial_eq n n 3 (by decide) (by omega)]

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => p * geo p k + 1

lemma geo_eq (p k : ℕ) : geo p k = ∑ i ∈ Finset.range (k+1), p^i := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i => p^i) (k+1)]
    simp only [pow_succ', pow_zero]

def stripPower (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,1)
  | t+1,n => if n%p=0 then
      let r := stripPower p t (n/p)
      (r.1, p*r.2+1)
    else (n,1)

lemma stripPower_spec {p : ℕ} (hp : p.Prime) (t n : ℕ) (hn : 0<n) (ht : n ≤ t+1) :
    ∃ e, n = p^e*(stripPower p t n).1 ∧ ¬p ∣ (stripPower p t n).1 ∧
      (stripPower p t n).2 = geo p e := by
  induction t generalizing n with
  | zero =>
    have he : n=1 := by omega
    subst n
    exact ⟨0,by simp [stripPower],hp.not_dvd_one,rfl⟩
  | succ t ih =>
    by_cases h : p ∣ n
    · have hlt := Nat.div_lt_self hn hp.one_lt
      have hpos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn h) hp.pos
      obtain ⟨e,he,ha,hb⟩ := ih (n/p) hpos (by omega)
      rw [stripPower,if_pos (Nat.mod_eq_zero_of_dvd h)]
      refine ⟨e+1,?_,ha,?_⟩
      · calc
          n = p*(n/p) := (Nat.mul_div_cancel' h).symm
          _ = p*(p^e*(stripPower p t (n/p)).1) := congrArg (p*·) he
          _ = _ := by simp [pow_succ']; ac_rfl
      · simp [hb,geo]
    · rw [stripPower,if_neg (fun hh => h (Nat.dvd_of_mod_eq_zero hh))]
      exact ⟨0,by simp,h,rfl⟩

def sigmaFastAux : ℕ → ℕ → ℕ
  | 0,n => n
  | t+1,n =>
    if n<2 then n else
    let p := factorBase n
    if p=n then n+1 else
    let r := stripPower p n n
    r.2 * sigmaFastAux t r.1

lemma sigmaFast_spec (t n : ℕ) (ht : n ≤ t+1) :
    sigmaFastAux t n = ArithmeticFunction.sigma 1 n := by
  induction t generalizing n with
  | zero =>
    interval_cases n <;> simp [sigmaFastAux,ArithmeticFunction.sigma_one]
  | succ t ih =>
    by_cases hn : n<2
    · interval_cases n <;> simp [sigmaFastAux,ArithmeticFunction.sigma_one]
    rw [sigmaFastAux,if_neg hn]
    let p := factorBase n
    have hp : p.Prime := by rw [show p = n.minFac from factorBase_eq n]; exact Nat.minFac_prime (by omega)
    change (if p=n then n+1 else _) = _
    by_cases heq : p=n
    · rw [if_pos heq]
      have hprime : n.Prime := heq ▸ hp
      have hs := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hprime
      simpa [Finset.sum_range_succ,Nat.add_comm] using hs.symm
    rw [if_neg heq]
    let r := stripPower p n n
    change r.2 * sigmaFastAux t r.1 = _
    obtain ⟨e,he,ha,hb⟩ := stripPower_spec hp n n (by omega) (by omega)
    change n=p^e*r.1 at he
    change ¬p ∣ r.1 at ha
    change r.2=geo p e at hb
    have hd : p ∣ n := by rw [show p = n.minFac from factorBase_eq n]; exact Nat.minFac_dvd n
    have hepos : 0<e := by
      by_contra! hz
      have : e=0 := by omega
      simp [this] at he
      exact ha (he ▸ hd)
    have e2 : 1<p^e := one_lt_pow₀ hp.one_lt (by omega)
    have hr : r.1 < n := by
      have : 0<r.1 := by by_contra! hh; simp [show r.1=0 by omega] at he; omega
      nlinarith
    have hcop : Nat.Coprime (p^e) r.1 := (hp.coprime_iff_not_dvd.mpr ha).pow_left _
    rw [ih _ (by omega),hb,geo_eq, ← ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ← he]

def fastSigma (n : ℕ) := sigmaFastAux n n

lemma fastSigma_eq (n : ℕ) : fastSigma n = ArithmeticFunction.sigma 1 n :=
  sigmaFast_spec n n (by omega)
def mass (xs : List ℕ) := xs.length + xs.toFinset.card

def through (xs : List ℕ) (m : ℕ) := xs.filter fun x => decide (x ≤ m)

def leftOf (xs : List ℕ) (t : ℕ) := xs.filter fun x => decide (x < t)

def fromAt (xs : List ℕ) (t : ℕ) := xs.filter fun x => !(decide (x < t))

lemma mass_cut (xs : List ℕ) (t : ℕ) : mass xs = mass (leftOf xs t) + mass (fromAt xs t) := by
  have hp := List.filter_append_perm (fun x : ℕ => decide (x < t)) xs
  change (leftOf xs t ++ fromAt xs t).Perm xs at hp
  have hd : Disjoint (leftOf xs t).toFinset (fromAt xs t).toFinset := by
    simp only [Finset.disjoint_left, List.mem_toFinset, leftOf, fromAt, List.mem_filter,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    grind
  have hlen := hp.length_eq
  have hcard := congrArg Finset.card (List.toFinset_eq_of_perm _ _ hp)
  rw [List.toFinset_append, Finset.card_union_of_disjoint hd] at hcard
  simp only [List.length_append] at hlen
  unfold mass
  omega

lemma mass_lo (xs : List ℕ) {m t : ℕ} (h : m < t) :
    mass (through xs m) = mass (through (leftOf xs t) m) := by
  congr 1
  unfold through leftOf
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : x ≤ m
  · simp [hx, lt_of_le_of_lt hx h]
  · simp [hx]

lemma mass_hi (xs : List ℕ) {m t : ℕ} (h : t ≤ m) :
    mass (through xs m) = mass (leftOf xs t) + mass (through (fromAt xs t) m) := by
  rw [mass_cut (through xs m) t]
  congr 2
  · unfold leftOf through
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x < t
    · simp [hx, le_trans hx.le h]
    · simp [hx]
  · unfold fromAt through
    simp [Bool.and_comm]

/- The cumulative mass equals the input count plus the distinct image count. -/
private def scoreOK (m k : ℕ) : Bool :=
  decide (k ≤ m + 15 ∧ (k = m + 15 ↔ m = 195 ∨ m = 403 ∨ m = 434) ∧
    (687 ≤ m → k < m))

private def scan : ℕ → ℕ → ℕ → List ℕ → ℕ × Bool
  | 0, lo, j, xs =>
    let k := j + xs.length + if xs.isEmpty then 0 else 1
    (k, scoreOK lo k)
  | d+1, lo, j, xs =>
    let mid := lo + 2^d
    let a := scan d lo j (leftOf xs mid)
    let b := scan d mid a.1 (fromAt xs mid)
    (b.1, a.2 && b.2)

private lemma scan_spec (d lo j : ℕ) (xs : List ℕ)
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x < lo + 2^d) :
    (scan d lo j xs).1 = j + mass xs ∧
      ((scan d lo j xs).2 = true → ∀ m, lo ≤ m → m < lo + 2^d →
        scoreOK m (j + mass (through xs m)) = true) := by
  induction d generalizing lo j xs with
  | zero =>
    have he : ∀ x ∈ xs, x = lo := by
      intro x h
      obtain ⟨h₁,h₂⟩ := hx x h
      simp only [pow_zero] at h₂
      omega
    have hc : xs.toFinset.card = (if xs.isEmpty then 0 else 1) := by
      cases xs with
      | nil => simp
      | cons a ys =>
        have hs : (a::ys).toFinset = {lo} := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_singleton]
          constructor
          · exact he x
          · rintro rfl
            rw [← he a (by simp)]
            simp
        simp [hs]
    have hm : j + xs.length + (if xs.isEmpty then 0 else 1) = j + mass xs := by
      simp [mass, hc, Nat.add_assoc]
    simp only [scan, hm, pow_zero, true_and]
    intro h m hm₁ hm₂
    have hml : m = lo := by omega
    subst m
    have hf : through xs lo = xs := by
      apply List.filter_eq_self.mpr
      intro x hmem
      simp [he x hmem]
    simpa only [hf] using h
  | succ d ih =>
    let t := lo + 2^d
    have ht : lo + 2^(d+1) = t + 2^d := by simp [t, pow_succ, Nat.mul_two, Nat.add_assoc]
    have ha := ih lo j (leftOf xs t) (by
      intro x hx'
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx'
      exact ⟨(hx x h₁).1, of_decide_eq_true h₂⟩)
    have hb := ih t (scan d lo j (leftOf xs t)).1 (fromAt xs t) (by
      intro x hx'
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx'
      have h₃ := (hx x h₁).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h₂
      exact ⟨h₂, ht ▸ h₃⟩)
    change (scan d t (scan d lo j (leftOf xs t)).1 (fromAt xs t)).1 = _ ∧
      (((scan d lo j (leftOf xs t)).2 &&
        (scan d t (scan d lo j (leftOf xs t)).1 (fromAt xs t)).2) = true → _)
    constructor
    · rw [hb.1, ha.1, mass_cut xs t, Nat.add_assoc]
    · intro h m hmlo hmhi
      simp only [Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      by_cases hmt : m < t
      · rw [mass_lo xs hmt]
        exact ha.2 hl m hmlo hmt
      · have htm : t ≤ m := Nat.le_of_not_gt hmt
        rw [mass_hi xs htm, ← Nat.add_assoc, ← ha.1]
        exact hb.2 hr m htm (ht ▸ hmhi)

private lemma scan_join {d lo j j₁ j₂ : ℕ} {xs : List ℕ}
    (hl : scan d lo j (leftOf xs (lo + 2^d)) = (j₁, true))
    (hr : scan d (lo + 2^d) j₁ (fromAt xs (lo + 2^d)) = (j₂, true)) :
    scan (d + 1) lo j xs = (j₂, true) := by
  simp only [scan, hl, hr, Bool.true_and]

def entries (n : ℕ) := (List.range' 1 n).map fastSigma

lemma range_mem (n x : ℕ) : x ∈ List.range' 1 n ↔ 0 < x ∧ x ≤ n := by
  rw [← List.mem_toFinset, List.toFinset_range'_1_1, Finset.mem_Icc]
  omega

lemma through_entries {m n : ℕ} (hm : m ≤ n) :
    countSigmaLe m = (through (entries n) m).length ∧
    countNonSigma m + (through (entries n) m).toFinset.card = m := by
  classical
  constructor
  · have hset :
        (Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x ≤ m) =
        (Finset.Icc 1 n).filter (fun x => fastSigma x ≤ m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, fastSigma_eq]
      constructor
      · rintro ⟨⟨hx,hh⟩,hs⟩
        exact ⟨⟨hx,hh.trans hm⟩,hs⟩
      · rintro ⟨⟨hx,_⟩,hs⟩
        exact ⟨⟨hx,(A202277Images.self_le_sigma x hx).trans hs⟩,hs⟩
    rw [countSigmaLe, hset, ← List.toFinset_range'_1_1]
    rw [List.Nodup.card_eq_countP (by simp [List.nodup_range'])]
    simp [through, entries, List.filter_map, List.countP_eq_length_filter, Function.comp_def]
  · have hset : A202277Images.values m = (through (entries n) m).toFinset := by
      ext y
      simp only [A202277Images.values, Finset.mem_inter, Finset.mem_image, Finset.mem_Icc,
        List.mem_toFinset, through, entries, List.mem_filter, decide_eq_true_eq, List.mem_map,
        range_mem, fastSigma_eq]
      constructor
      · rintro ⟨⟨x,⟨hx,hxm⟩,rfl⟩,⟨_,hy⟩⟩
        exact ⟨⟨x,⟨hx,hxm.trans hm⟩,rfl⟩,hy⟩
      · rintro ⟨⟨x,⟨hx,_⟩,rfl⟩,hy⟩
        have hxs := A202277Images.self_le_sigma x hx
        exact ⟨⟨x,⟨hx,hxs.trans hy⟩,rfl⟩,⟨hx.trans_le hxs,hy⟩⟩
    simpa only [hset, Nat.add_comm] using A202277Images.values_complement m

/- Each set bit names a value that the finite divisor-sum table must leave out. The certificate also checks how many lie in the base cover. -/
def gapMask32768 : ℕ := 0x41140011000040100040000040040010100010140010100001000000140000040000040001140000100000040051100000040010140000000000140051100051000040000001000040140050000011000050140050000010040040140010040050000040100041040050140050140050040000140001000010140011140000040011000050040050041010040010040000100050040040000041000010040011000001140010140050100050100000100010040000000010100040100040000010100010000050040040040001100050140011040010040040000000040000000011101050140011000000001040140040100010041000100011040050040010040000000050100040040010140001100050001010100041100010040050040001140010041001000051000040100050000050001010000041040051041010000000140000040010140011040011040050040051000040040050041010040000140001000051140000001000000000140040001010140010000050100010100041000040000010040010040040000010141000000041101000040050001040100050040040040050041000000051000011040050140010040050140000040040000000140000041000100041100040140010000001140010040000000010040000100010040040000010001010000011000040040050140051000001040041000010040010040001040040100050100011000050100040140051040011100010040000140050000040040010100000000010140001000050140010000000000040100040000001040051140010140010100001040050040010000011000050100001040050000000040000040050000041000010100041100010040001100040000010040010000050140010040001100050000000140011000011100011140010040051100000040050040000040051140041140050000050000041100040000050041010100000040000000000100000100050040051040010100040140051000011000010000010100010040000141010000050000010100040040010040050000011100001000050140001100001041000140001040000040010140040100050100000000000000050000010000010000050000000140000100010040010040001100050000000100010000041100040040050000000040010040050100001101010040000140050040000100011040050040010100000040050100000000010100051000050041000040001000000040041040010040010000041000050100040000010040050000051101040040051041000100011100000000010040010100011100040100041000000040010040040000010100000000050040041100010040050140041001010100011100050100010040041000050040011040000040040000050100040000001140050041050100040040050040010140011000000040000000040000011040010000050040000000000140000000050000041000040000040040011100011100010040041000010040010140001140050000000100040040010001010040010040041000050140000000010000050140000100010000050141000000050100040000011040051100010000040100001001000040010100010040010140011000050000011000050000040140000040001100050100010041040000001000010140010000051000000100051140000000040040010040050000000100010100041141010000010000040001040040011000040140010040001100051000000140010000000100040000041040050000040000050000040000050140010100051000040100040000010040010040000000050000000040011100040040010040050100001040040140050001010040050000000040000040000100010040040040010000000140050100000000011100001100050040040100001140040140001000000100040100010000050000040100050000050000010140040100051100010040050100010140050000001040000100001000050040040000010040011000010100010040000140041000040140000040010001010100000040050140050140000040040101051000051100050100010000040040000001040040011000011000010000041040010000001100010040040000000140000140040041000100011040050000050040001000051000010000001000001040000100010040010100000000050040000100050040000000050001010040011100040040050000001000010100010000010040040100050000001000010001010140050000040100050040040000010100000041040040050040010000010000050040000100040000000100011000040100001100040140010040040000000040050000011040010040010100041100041100040140011000011040010000010040010000000040000040040040011040040040050100010000050000000040050000001100011040000140050001000040010000010040050141001100050000011140001000050040000000000140050100050000010000001000010140011000011000050140051000040000050141010140011000001100011100040040000000000100040000040000000140010100010040001040011000010040051040000100010000000140051041001040010100041000010040000140050100000000001100040040010000010140050000000000010000041000010040040040051000050000050140000000010140000000010040000100011040050000040100001000010140010040010100001100000040000100001040040040011000010100011100050140050000001000011040000000010141000140040040000000000000010140051040000000050140040140010000041100010040051100011001000100010000001100000040010100040000010140001000041040011000000040050140000000011040000100050041051000001000000100050000010040010040050000050100000140011040050000000100010040050100050000011100040000010040001000010000040041011000000040000140040040050100000040050040010100000000010000041001000140010100041140010000001000011040050040011000051000001000040000050000010140050040001100050040000140010040040140000000010000010040011040051140000000010040000101010000001100050100040140010001040000010040001000000000000000010000050040000000010000051040010040050100041040010000001100050040040040001100010000050100051000051000040140010000001140050040000040001000010040000000010040001140000100050040010040010000040000010040040040010100050000050000040000050140010000011040000140011040040000001040010040050000000140040100051040011000040100050040000040011100010000050100001000001140040000010040050140000000040000040101050000050100000000000140010100010040010100001140050000050100000040050100040100011000040040050040050000010100000140011040050000040141000000011000000100010100040141000000040040050001010040011140041000050040001000001000010040011000011000010000040040050000001040010040001040010000010100050001000040000100010000050000001100010040001040010000040000000040040040040100050040000000050000050000010040000040000100011000041040011140000141050140040040010140000140010040000000041100000140011000011140050100001000050040000100000040050000000000050000050101040000050040040100050040010100010000000040001000000140010040010040050000000000050040041140000000010100051000000140050140050040010000001000010000000000011000040100050040000000050000000040050000001100010040000100010000000001000000011000011040041040050141000100040000040140010040000100050100040040010000001000050000041040051140000000010040040100001100050040050040010001010000040000000000001100051041050040000000040100010140010000010000040040010040000000010100010040040000040040050100010000050100001000040040011140001000040000040000000040050000050000010100001100010040010000011000040040011140040000000140010040050040040000010100050100010000040040001041010040010100010140050140041000040000010140050040040100040100040040010101000040010000010000010140000140050040000001001040010040000040010100050000001000011100000000010040000040000100010140010000001000000001000000050040000100010000050100011000000000010100001040010100040000050040011000010000040140041000010000041100000000051001000000010040011100010040040100050001040000010100010000050040001140011040040100010040040000010040040000011000050000010000041101010040000000010040010100041140040000050000000000050040000040011000000100010140051100041000000040010001000100010040001000050000000140010040050000000100040140041000010040050100040040010040001040010100000041000000001000010040011040010100010000050040011000000000040040000000000040050140050000050000001000010000051000010000040000010000000000041101010000050000001000000040041140011000000000010040040000010040010040050100000000000000040040010000000100000000050040011000000100050140011000051040000100010000000100001000010000011001010000010000040001050140040000010040050000011000040140010040000000050000000040000040011000010040000140000000000140050100010000010140001000050040001140000000040000050000011000051100050000010100001000010040010000000040040000051040000000011100010040040000001000050040040040010000000040010000010040010000000100050100011000001000000100010000000100000040001000011001000140010040000000010140010100050000000000001000040100010000010000050000000040050100000000050041051000010100000040000040010000010100000040050000000040010040050000000000040040010040000040010100001000050000040000010000000040041000001100010100010140050000000000010040051000010040000000050040010000000100010040050040001140010000000000011000040000000040050000011100010100050000000000000040000100010000000140011000040040010000000040050000000000010040000100010000000000001000000040010000010000010000000000010000000000010000050000000000010000

/- Each word lists 512 consecutive divisor sums in base 2^18, least significant digit first. -/
private def sigmaWord : ℕ → ℕ
  | 0 => 0xffc02500144001fe00e0002dc00d8002640186001f800bd002a00111001f400fc0024000f8003a800d20021c0126001ec01008029000e8801e801110024c00e8c030000b580214017a001e000b4002be00fc0026c00f00021000e10027800d800220013e801d400af8030000e8801d00120001ce00fc002d000ac801ca012c002a000ab0026000c7801f8012e401c200fe0025800a80021c010a001bc00bd002e5010e001b800de001e000c0802d000c0001b20136001b000c6002a000bd001f000d80022e00ca80270009f001a60150001a400b40023000dc801f800ea001e000b60022800bd0019a010e001c800b4002d600b2801c000cc0019200f04028000960018e0111001e000948021000d5c01b000fc0018600ab8023c00918024000ff0018000900020000d20017c00f0001a400b40027000a20017600e0001b000ab0022200ba0017000ba001bc00c40021400888017d012480168008700240009d801b000b40016200bd0023000ba0015e00d20015c00828024000a50019000c30018000bd001c800894015200f800198007e001ee00930014c00d800180009d801b8007b001b200d3c01680090001b000be8016800a20013e008c0027000768013a00d2001380090001a000a80013400af80174009b0019800720016000d9001500070801e0008e8016800ab0012600818018800870013300ccc0150007e001e0007e0011c00900011a00b4001a000690011600a8001740067801c0008b8011000b40010e00770016800780014400b400108006300186009300130008400102007fc01b000600012000b6000fc007500150007800118007e00156006c8016c0063c00f200ba000f0006c001400069001200088800ea007080180006c000e6008c000e4005580193007e000e00072000fc007e00128005280100009600108005100120005e800d40090000f0006c80138004e000fc007e000f0004c801100074400c80075000c60063c01500049800c2007f000c0005a001400054000d80060000e4005a000f80054000b60088800b40043800f0005d000f8005a000ae004d001040051000b70078000a8003f001200049800a4005ac00c0005e800d8003c0009e0062000c00048000ea004b00098005d000960042800e40037800b40064c00a80036000c000540008c00480008a0043800f00033000a0005400084003f000b0003fc0080004e0009c0038000a8002e80085005a00090002d000b6003480090003c00072003e0009800360006e00460006c0028800c000348006800360006600364009c002ac0062003f00078002400080002a00070003a8005a002d0007800210006c003800054001f80079002e80050002a0006000230007c001c8004a0030c0048002400060001f80044002400054001fc006800180003e002a0003c001680050001e00048001e00036001880048001740039001f0003000120004e00150002c00180002a001680038000f000260016c0030000d80030000fc002000120001e000e00028000a8001f000f00018000900020000a800140009c00120007c001800060000e00070000c00048000d0003c00080003000060001c00040000c0001
  | 1 => 0x1ffc060001bc003fe02f4003fc017e805ca01e0005a00225003f601f80054801cb003f2032600438017a0066001b90043801f8005400249005f00177003e6024c004b001b00053001f8003e002be0042001ea006000195004a40276003d801710059602568043801ec003d201e0806c8016e00460027d003cc01b9005a001f2c03c802400048c01a78057c018f003e102fa004500168005a001a400480020e803ba021c004f801d10040c0230003b4018c0078001d1003f001da003ae01f8004e80198003aa02aa80510015f004e00199804740240003a201d880548015c0049a02a0003f0015a804d0021c00398021c004200192805d00157803f0026c0039001f80052e018f0038c01c80044401ab80580017a003cc02c1403c001518054001fe0043801c2003c00188005ac019500400023a00378014d005a001b900374022bc0372022e00498014a0036e0206004e00168004fa019c803b8021c003c001c0004cc01458041402760036001440054001ce0035c01f80035a01950061801740035601f80039001a28047001a28042801d40044a017300468013c8036702d000348013b0050001a4003f001a40040201bc80458017a0033e02220033c0168005d0018600338019e0033601b9005b0013380370022e003d801560044001a40032c02208032a017e8043801500048001dc00378012d8049201e84036001e00031e015e00510012a80364024900390016800420015a80314018c003b401b9c04b0014400360024c003480124804c0016f803e001ad0030601538040801b00030201ff0034801200057c0150003700180002fa01c200480011d002f6023000390013b003f00174002f001d400360017a0044401188038401e0002e8014400460018f002e4019980330017a005580114002de01b200318014d0044501a4002d8018f003a2013e803c8011dc0340025c802d0010e003c0013b003f001b0003000151804100144002c601a400330010980480017d002f801a4002be01b2003a80106802f401c2003480105004e00130802b401b0002f4015500398012c0033c01c7002ac0120003900195003100156002a60140404d800fd802a201f8002e80132003800126002d00172803c0013b003f000f90029601f8002940120003c2014580318014a0028e011f004000145802d001c5c0288010e00420015000284014400282017e803a8010e0031e017a0030000ee80350012c0027801d4002ac0114803c000eb8030d01b2002d000ea003c001500026c01380026a0168003f000e7002660199802a00117003c0013b0026001320031e010a0037401080025a01d10025800fc00320010680360016800252012680318010e00280018f0024c00dc804440115802880126002a0013b0030800e640242019cc02e800fc0030001260023c01680023a010e003c800d5002ac01500023400d38036001740026801380022e00f50039000d08028001680025801170032600f180224015000294011b802d800cc0021e01a4002ac00ca802d000ff00288010e0024c01180030c00f30022901740024000c6003e000e70020c01248020a013b002b800e40024001340027000c180320
  | 2 => 0x3ff0073802760094002a0005fc041d0069002d0007f80294007820380005f4023b8094b03a20072003600063c02990099002388065404b0005e802ac007e002df0067802f40084002f4008880234006400444005dc0288007d0032a007e00333005d6028e8090002a3005d203e0005d0022e00b4002f4005cc0348005ca035700870022b006a003bb807440264007b002fa005c004020063c0284008540226806e403a2007800252007a00309005b40333c06000364009300222005ae03a3005ac02b9809c002aa805a802d600732029ac085002700063004cc805a0021c007800276007e002d00059a02a30087002f40059603f0005940240009b002b980590030c006ae02f4008400214806040384006a8026400806026b805e803600058202fd00880023a0069c03d4005d0020e8075003a20057802be006000264809c002370064003a2005e80276007400261005c803a800684028c8073802070056603f00063002370088202b50075002b20055e02bc00728026d0057f03cf00558020100a8002a0005a002ac005520345007b8024c005a0031e0066001fc807e002ae4061003a2005a0024f8070801f98065403f8005a0022e0079e02ca005b002a000600027600870021c005800360805b802d0006f0028b0053002f40068a0245008e801f08052a04380052801ef006e002a00063002d1805940295807800252006c003020051c01ea8092402670051803000051602f7806c8021c0051203a9c072001e6006c002760050c03180050a02d00088801e30060c02f40050401e1807c002fe8050002be004fe0276008b8025680550032a00540024000780022c805b0027c006c0026c0069801da0055c0444004ec0201006900250805e802d0005a002258071c0249c04e2037200528021c007e002220055802d00053402d00078001d1004d602d80069001cf8070202e8004d002f4004ce021b0066801cc806e7036d804c801f800720028b0051002d0004c2027b0088801c8004be02ca00570025680700023a005100297005ac02680064801c3804b203c10052801c200820024c005a00258004aa0232806380288004ec0348004a401bd807800256805b802520049e0276006b401e0005100357005d001b9006c0020280494033300540023d8061801e60057c02ae0048c01f8006e002a3004d80246004ec02194090001b180482033cc0480022e00600024c004c002400056402760068001ad005200348004c801ab805f0022e0055802d6004e001f10069002010046a02d00055801a7007ec01ed804640288004b002f4005d801ce0045e02d80054001a2806c0020d004c802ac0045601e68069001e0005e802e80045001c2005c0028b004f0025c8044a0205806f0019b0044603100044401ef006c1023b8044002220060001dc005f40196804800384004980201005a001d880554021c00474020f0075001e60042e02760049801b9006c0025800428024900426023700588019ec04c002f4004f801b00069e01ce0041c02e80041a01ef005780189005a002aa804b0018780570028b00410020a0045c02140075001b00040a02940040801d40064001c380460025800516
  | 3 => 0x3ffc087004800099c040c00b9402fe808a40654007f802fd00c40037c80ab004578087003e000a980438007ee0501007ec02f880ea704380099803f600840042f00a8802f5807e2066600a80032a00ba00372007dc04c80095a03b100b60032a0096c0498007d403f000b4004b9007d00474007ce036b00f0002ec807ca04ec00888038400ccc03f0007c403e40095403f800a5802e8008e00666007bc031800a50041a009b00480007b603b100b90037b008700516008d002e200c60035d00850043080804050280a38032a00820047c00a2002dd80d0003d0807a005160079e035600b400348009240555007f802d900a200405008b00438008340406c0d6802d60078e05400078c036900a10038b807e0041d00ba003a300a0802e8c080405fa007f8033c00b4003480090004380077a038400c780360007e004cc8077402cb80c00045c0082803ba0076e043d00ac403090088004b0008e802c7009e0039c007c005a00076203b100ab002f4009d804520087002c280c3004380075803ae0075603b800c3402bf8075205828075003cc00b4003330074c03a8008c4036d80b5803570074605400089402b9809b003b880a2003f6007bc032c009a803738076505a00073802f400ccc0328807a8039c00840045c0099802b2007e004ec008a0031800a80035e80728045c00780032180c3002f4008f604ec0072002ac0098004980079803e280780035700c7802a900876042800714033300aa00373807a80420008ee03720096802d90070a05e74081002d00096003138087003f0007b003fe00a28032a006fe041a006fc02d000d800348006f804410078c03b1009480300006f2049a008b8029a00a0e03090090004380074403b100a0002970084c0510c0738029580930046e006e00372007e0030200d200292806da04560075003a800a200348006d403bb80834035480a8002ca006ce04ec0072002d0009da03c0008280399006c602f780908030f008c004f600768028800ba002f4006bc03f0006ba03de009c002850072c0498009600283808f00345007080492006ae0364008e802808090004380073802ac00b6003d0806a40354006a2035280ab0031e0069e0444007080337808d0031b00790034e007ec02e280af8028d406bb05d0006f00276009a002df0083c03c0007800384008b802f40068603d400684030180b94037c80680034200720037200a00026e8067a0492007c8026d00960034800700045c006e40326009b0026a0090003c6006c002688089003b10070804440066602cd80a500294006c0046e0075002e20093e031e0065c03300088803840087802610065604f680654025f80ab0031680870032a0064e03100092403600064a03fc00648029a00a2002bf80730036d8064203d84093002880063e04600087002568096002ee0068803cc0072002b8808a4028b0077404b90063002ac0090003480062c03180069002e680c98024f00746039c0062402c7008300381c062003840075c02f40082802880070004ec006180276008d602aa8075003900061202f78090002e80060e03e9007e00244809c002d78060803060066003f000974024180654
  | 4 => 0x5fe80d5803c0009fe066600de003be80e400546009f8068a009f6057480e6c03fc00bf4068a009f003f0010a00540009ec05a000a5004a881128044400a8c05cc009e4051000e5204ec00be804f200c5a045200d9c0405009da092400ac803b100d2004ad00bd004ec00b4004c880f20046e00a9c069000a50043800fc00499809c8055500a2c0556c100803a980ab006f200bb803de00e1e04ec00a2005e800a50049200cf8040200d80069000a8003e700cf005d000a1805a0009ae043d012e403a0809aa061800b1004ec00ce00439809a4054180ca805e800cd8039c00a2006e40099c039a81180048300b8804ce00a80043280dc0052d40a00071580990039600f60049800af005580098a057300dd003cc00986069000b70039180cb004fb00bd0066600ae0042800ca8038e80bde05fa00978041400db60574809d8054000972049a0120003cc00a00060b0096c044100de00528009d804b600c78041d80e10038580af107a10096003de00d80041a00b4006180095a04ec00c78043800956057800c00037f81074048a8095004aa0094e05e800d9003b10094a070800c30037b00e40040f8094405a0009c004b680d68044a00c60056a009d8037680c50054600a90050700936046000ed003cc009f406e700930045c00e2e04050092c051000cc0044e80d80036f0092607770092403f000d20048d80af804920091e046e00f70041d009b405be009d8036900f800498009900528009f0057300c1803a200a60054e00ae003b100d1a047f4090806c00090603f380c08036180ad4067cc0ab0036000d20051600a640480008fa04ec010e00390008f6054000960040b00dc00516008f004e000abc03e900be803d8008ea070800948039600ea003e580d900474008e2046e00bd80402008de069e008dc03a800e4004290094004ec00b4004ad00ccc034f8093405d000bd0040200bc003db008cc05f100984042180d80034b00a8c05e8008c4038400d2005f4008c00462008be043600e10034680b4006180093003f000ba003d080948051000ae6043d00e380396008ae063c009f0034080b90041280a6804ec008a6046000cc0046e008d105e8008a0033c0115e041a0089c045000900057300b7803b40094c058280a50033780c60042d809d005340096003bf00cd0033480b400690008e8033300b600483008840510c09c0047b80e880330008dc04fa00930048000c4a03fc00948047700a2c03b480d00036000872074400900037200b4004ad00a2004380086a03f480c3003ff009a004ec008e8035700fc0042f00860057c0085e046e00c0003228085a054600ba0037200c8004050085405100085204d800b18031e00af8055500918031c80cc004bf008f80426008ac03c7c0ea003900084205f40084003ba00be003f0009cc04f6809e403de00af803150090006c800834031380be203ff009d8041a00a80039500bd004380082a05b680828038400d20039180824041400822052b00f00030c0088004c200a2c034500ad0047400898057c0081603f000bd0030780b40055400810030600bae04440087004b00095a03c780cf003480080605780093003d080ab0
  | 5 => 0x7ff00c78056a0138005be00bfc06f000e6405a000ff8047d00bf6099900f0004ec00ff005d000fc005fa00c600604011d005a180bea078000d08047701680053580ca806f840be2076200fd8055800bde07e000e4004ad0112a059100d90072c00ccc052e80fc804bf0101b09b000bd0046e010e0063c00bcc05e800d800627014b804da00c6006e400bc40630010e005f400c40066600e1c05240150004b000bba092400bb80465011f605e800e1005dc00c24068a00f9805e800dce077700c300460812c0057a80c5806c000cc00627010dc045d80c9407e001170045c00f80051600b9c087000b9a065401080045900dec07a800b9404578138006e700ca8065400b8e050f0129004f800b8a07ff80c78057300f60059400d3005c400f0005fa01130045000c3c095a00b7c04ad010e0056400dc8063f00d20050480f48052b00bf4078200b7005a00160a056a00be005b800c00068101180044700b660778c0f30048000f3006e400bd006e400b5e04fa01248044280fc007cb00b58044100f20065b80c40075000b52058281230043e00c60069e00d5c0565810e00594c0b48063c00d8c05b000f8404a400bb009ac80b4004380114004ec00ea005a000cde05460124805e800be0069000ba0043381200057300cd0065400b2e06e400ee8043080b2a087000d68042f01026054000b24074400e40058981030042c00d5c071c00b1c050280ed0065400bd0063000b1604da816b0048300b12074400bb804fe00fc0059400c18060480dce052f80eb8046e00e0007e000b04042180ff205fd00d38066000b7c053200ea804f500b2f083400c90045c0144004cc80af4057c00af2078200fd8041a00aee066600e700480011d0052080ae8075000ae6052b00e8804b000d14076200c78046e0104005be00c70057000ada051901268045600b40088800b8804e300fc0054480ad0056a00f0004bb00fa4040c80bd0087000b4004a400e60052b00e10066180ac2057501080057c00abe064a00b280406812e405dc00b98055e00ab605a900fc0041f40d8007df00cd8040200e4004ad00aac07e000aaa05a000ff0043800d52063c00c3003fd80e3006a500aa005ca00d20055c01110043800a9a06ae00a9804c8011e004a280a9405e800cb4058a40f30048c00afc087a00a8c043800f0004f381008054600a86049b8111004bf00a8207f800a800438010e0051600a7c05b680c0005fa00f00044400a76062000d14048001110051600a70065400b1c04ec01000042000dc8073c80a68044a00de0069000a64053400a62052b0124803e400be006e400b5804e780dd004dd00a5806ae00cf6048680dc803df80af008b800d2003de00eee048300d80052800a4a05a000db804a400b40069380ab0042f01380053580aa805a000a3e056a00f50051000a3a067200c4803d500ee0047880bb006db00a3204f700f0003d200c3c070000ac803d080f97065b80ab0051600c0604ec0105003cd80a220771c0a20055800d80046e00af0051000d8005460111003c900a8c073800a1403c780d7005d000c98066600a80046700d68048900b80065400ab003c3012c0046380af805d000ad4
  | 6 => 0x7fe00e00079e00dfe0762012a8053e8107a08ca01458053d01436069000df40a2000e7006c8013b0053a0120009ed00ff005a90129007e900de806f600de60700018600535810e0095a00e58068a016e0061200ddc078a810a406810127806c000dd609d800dd40573014a007a101320078000dce060b01440063900dca0adac0dc8056a01740060780ee006e400fc008ee015f0052800dbe080a011d005e801250067200db809d800f9606008150005238107408f600e40057c013ce088800dac079800ec40708015f0051f00fa008b580da406270123006c480ee807e0011b80682014cc051a80dd50a8c010080558013600690010f4076380e4007c0013b0061e00d8e086500d8c051481d40065b80d8806c600d86072301208069000d8209f601038058e0120005e8010e008b800d7a065401380050d011b8093000eb8050b8130007fe00e38075000f6005e101590056100d6a09d800de007080140005dd80e1006b4010b606a501480054600ea00aaa00e7005028132007440100806ae00d5605d68134c06c000f4008b800d50056a01560063c00dc8088800e10082c8138004fb00dc007c40126004f98155406b280d40080400d3e0746011a804f680fe4092400e10054601560078180dc0069c00e70066b0186005ac00d2e07b600d2c05f101190062e810a0083a00fcc05f4412c0050c40d220bd000d200534012fe05be01170073800f00062701178062d00dec08c000d1405a001500074400d10068a00e1c06e4015f004e480d800834010e004e301320070380d0408af00d0206fc8115804e001360079a00cfc0558013da076200cf8078000d8005ac817a004db80cf209720108005d60114005a900cec070800f840708012b0054000ce60a2c00ce4052b013c0066600f78074400d5c05a20112806c000fc0081600d9805100168c059e80f24066c00da407a101118054600d5c09f400ffc04cc81110060180cc807bc00ea00604014c8051000f5408ee00dc8057c0110006ba00cbc06ee80cba06ae0180004c500cb6077000cb4066601359074400d80065a010e0058d0120004c080e800aa280d2004bf01260058980f30080400d14064681248065400c9e076200e7004ba81550069000dc806db00c9607e0011d004b780c92083c00f1804b601680061200e4c079800c8a05e3810b8056400f0c07ff80c8404b18126007b840e5006e400d2005e8015f004ae80d00096000c780654010a0057480c740708012b4060e0109804e600c6e08dc00e640558011fa05d480f80067b00d2005ef01300059700c62099900c6004a4013e0063c00c5c06c000ce40708013e804a100fc0073800ed004ec0107005fe80cf0097200cc005630106805748100807bc00e10049b011c6067b00cb8062400c420711c1680049800d3c083400cc00585012c0065400ca8061e00f4205e8011ac054000c320a2c00c3004920104005be010e006a080d5005b681170057c00c26085000d20048d81680060780ca806c000de006c801028048a80cd0086100e8805e801020054a80d38075000c1205df81450048600e7c070e00c0c04c801180087000c08071700ccc05438145804bf00dc0
  | 7 => 0x7ffc2220065400ffe0a8000ffc07350168008ac0107808af014a006fc81548067b014400d1400ff005fa017c006f9013dc093000fea07788168008040112c0a21812b406540198007e0010e007f20108009d80199805f280fda0ab90130805f10184006ee80fd40afd40fd208b8016800732012fc093e011100630016da08f70121007e60114006e78195005e9810540ce60106807e001680076200fbc08b80174007620177005e500fb60b2800fb40703816c007a1014d0088800fae07620180007110109009d800fa805df01b6c093000fa4087000fa209990160005dc011e00a640144005da816e00753010d80b4000f9606d28168c05d7812b40a2c011d00666014c0083401050099901014087001a2805d30102c0914011dc06ff01af107f800f8007c20145806c8014a806a8010740db60100805cd014a007380156007bc00ff0087a016580744010e00a8000f6c05c8818c007e900f6808ac011a0081f016500654010000a5601278069c0186006ba00f5c094800f5a073501b00063c0132209c680f540603014700a5a80f5007aa00f4e076201c20061801340099c00f4807980146006af80f4409c00144007b08145805b800fc00bde0117005b68160a0726013b008700102c07a80144806db00f320b050112805fa01c8006a501098079800f2a089d015f0068400f2609d801380062701430082ec11d00a0e00f9c069e0142805aa812240b4000f1805a901a4007f501008078c012c007538183005e800f0e099900f0c08b80141007cb00f0807860120c06c9c1930060300fc00bfa0106805fa01400078c013b0087000efa0708013f806c00112009d800f78059b81c56074400ef0095a00eee07e00154005e8010500a48814a0059701500068580f7009000101408dc016b0061e011dc08b200edc0592816c0091500f78081300ed6071501b00066000ed209b000fc006ae0156e067b010f00768011c407bc0157005d000fa00d2000ec40589813b00771012680804012c006e401554076200eba094200eb80654017a0067080f30092400eb208b8016800582010ca0896011a00580815e007f8010a0092700f60066981388057d814400b3280f78057c014a008dc00e9c087000f2406db01998057900e96088801260069301560071580e9008820122a07cb014d0057480ec70b4000e88066f01860065b81170074400f00077881358079800e7e093e00fd805cd01a4006cc01148073e00e76080d81590058bc0e720ba001158056a0134006e400e6c09990120006c48133805be01320086c00f000630014d208dc00f88073200e5e064a01b9c05e800e5a0a8c00e58067801320073800f2807e00113406f681728055e010600a2c00e4c05a00144006b581290092400f6c06e40130806b880ec409ec0105005580199e063c00e3c072000f9009d8012f805b200e3609108111005a0015c006e700e30095a00f000635016c006588124808e800e28054f0144007770120007f800e220703816b005be00e1e09a000ed006b28146a076200e18070e0138006a5012c8054780f340c3340e88060c014a00690010e0070800e0a069781900065400e8c093000ee805c401680
  | 8 => 0xcfcc1320080401ce007e0011fc09d8012900ae601e1007cb011f60a800159006bb817f00a2c011f00ca80135c085001a4006b8818c00b40011e80708019e6096f012e80a50012c00a5601e0806b4012fc0b6001470080d017d00861011d808ee017a008f801c9806af811d20e880126006f601c80085e015600af8012840859818f00a2c011c60a64011c406a981f1408ee0168008e2012c0095a0195006a6813240e2e0154806a5017a00888012900ab00144008990199806f00160a0b7c011ac0870019e00a05011a80999011a607b98210006e7011a20bd00130808dc01a40095a0119c08d0016c80843019000699014200ddd013380723017700889816800a200118e07af0196407e9011cd0ca801410069301f8008340118409d8011820bf4017580690013be0a3a015cc068e81d400906012900a8c0120c07a4817480870016800c980117006e4017400930015e008b80116a082c8220806f6011ec0bd001164082c81730089d011600aaa01800085e0172806828115a0d5c01230077401b6c0796814d008ac01500086a81a8007ce011e00b7c01248067c81d100960011480990011460a56018fc069cc13c00be8014b8067801700078c012d80d068113a08ca018f00675014ac0a100156006c0019a00b43011b8089a0112e08a401b9006f9012000bce8112807bc01e000781811b8094801494087d818c8075c0127c0c24011d00708016d0080701868099c01116077a818000870012240d90012a806ae01ddc07770110c08880140a09ab016b80663011060bd1c16500750016b008fb811f80ae6010fe077001e0006a5016800aaa0118806e4016a00a80010f40937810f2083c01cc806f6013600a6b0117007a101b0407f0810e809c00151207e0018c00655811940ec40135006c001680080a014400870011d00a050186007980118009d801158064f81f80082c812280924014400953016680738010ca0a8c0142806ae0198607cb013300bd0010c2086f0165806480141c0ccc010bc064681650097e01248090001500075081f7c0643810b20ae6010b008b801640080a011b8096001404089d01ab8063f010a60bd0010a4063d81ad009d80156008520109e074601810083a013000b6d0114006d201aa007428109409900109209cf018b006ba0118009ae018f00681017a00819c10880af8010860850016080631816290bf401110063001ba008b20107c08e80107a087001a700759012000b9481074076b0174007fe012d0083a0146a0731017c406c00106a0e88013b00627015e0072d813b008e9812c0081f018000762010e00992010e007e001e0007ad010e008dc010ec09d801900061f810520bce81458061e017a00834010d809d8011d007a581790061b0180c0984011100619817200a6b010400b400103e071c01a1006600103a0a320129007a10177607a1013b0081c013740934015980672010bc0ccc0102c0610818c008700136808dc010260711819980870010220ad401020060c01d40070e0140008c2811640924015780654010e00af00135007038174207cf8101009b40126007a8015fc0604813440bb80118806e40156008e681004080401104
  | 9 => 0xbfe814000a02018c008c002400077e813fa0db6015180a6801ce008bc813f40ab0017f40ae602228077a013ee0f42013ec077881a900bb0817e80ad1015c0094c01a8808f7016c00d4a013e00774022bc0930017a00c78013da0b4001a780771013d60d2001d1007bc01c2009a0815a80cde0147c09f401ca407e9017c40c6c01458076b01e400bd0013c40abd8155409ec01fb008ee014800b8a013bc0943821c00942017280a35017ac096101aec0763813f912e4013b0081601bc0089d0195009d8016800a0501f4808dc014400b7c015780870020f009b8813a00b580139e0a5601e0007f5014640e100195007bc01c5609d8013940bd001392098181a18075601f800c710138c07a101a100b70c13880c06014a0088b823a00804013820df20180008ca01a0009060137c0a96817640a8c01c800798014ac0dc80150007bc0208009720183809ba0136e095a019e80a200136a0e100136807e001f20091b0163009b4015d20bd001e7807920135e0d2001740074281c000915013580e2b016b6087681b90073f818c00c9801350084c01d4e0b7c0151809a80134a090d82400073b013460c4381344097e01b000be8014c809a2017fa086c01bd40798017c00ec401338073501c200868817100d200146409530199808a60132e0b36015f007e00218408fe813280a50015720c1441b000780013b00e6581950072c01d40085e013a80b880131a09d801c700834016ec0c78014280727819700b43017a00a5c0130e08dc022200724814d00e1001308089401b860853813c0098401a4009fb0195808dc012fe0eee0139808280195008e8016c8097e013e0084c822bc08e6814740c5a01398071a021c00984013b00a48813800bb0819380762015a00c40016b0071581c20095a012e00d80014a008dc0192807800177e0cf3017a007110192009ed013600a68012d20aa8020e80762012ce0afe013f8095a01cc008d1816800a8c017460837819080834c12c20f61012c0070801ddc0906019e00a20012ba08ca018f80870012b60e38012b40703821c00a2c012b0095a0156009d801c5c0700813d40bb801740090001a200829814200c57013b0093a81c8006fc0165c0ae20145806fa81c150ca8012980a2c01320089d01dd006f7815d20e88012900924018c0081f013200ab00184808b381d4006f3014400d20015300750018b00976816380a0e0127e0a0201a4009480127a0b9a013380762026c0081481274093c012720ae601d1807ec012fc0bbb017a006e8818900960015100b1c0138c08dc01a9c0777016140e070126006e4018800a2c013000aa281740089d01d7006e1014d60bd001254099001a8208e6812e80a20015fc080301c0006dc813000fff0124806db01860093001a2809d801242092d81b30083a016800aaa013b006d681d40097e012380b94012c00999018480747012320bde01ab8076201d4007f50122c0ba00122a09d801838072c015cc0c0801224077401f800b130122009120121e087a01fb007c8012b40b5e013c8082801820089d014b009d381728094b4198006c60120e0fc0012c006c481c700877817a00906014a007e381950081f013b0
  | 10 => 0xbfd01d5809ea017bc0ee001758089d027a90b22015f80afe01bc00b9101d480863416a410f401a58096c01d400a2c016c00f30016800a4882490083701c200ccc017a0083581d300f42017e80be2016bc099202310083281b000db6015d80ad4022200a80016900d5c01a340a9881d18082e015ce1110018f0082c822500b1301b200ae6015c60af001f7c09cf015c20ee2016f8095a028800a56015bc0c30016500c4e01ef00954015b60cb001cb0082381f620a8901b200dce016800a1e01d94087001a041248016b008a601ce00b67016800bd0019620ab482760081c017a00ca20159c0b4001ea00a23015980bbb01e8409728210008dc01592117001590087001f2e0ad4019e00ac8016440b1301f800a8c018a00ee3815840811822800af5015800c600157e0ccc02220080e816800d7a01da0085e01ca00964817fc0e2b017700c1c01e0008b2019bc0c860156c0808825800c21015680bd001566099e423d80a20017140fff0156009a201c80095a01b000ab0019a40a0501ee00801016001260015f007ff81e600ba0019980bf401a4009d801e0009fd8154a0d5c016f8092402886094f815440aa4015420d65021d807f80153e0d820198009d801c500b7c015380ccc015cc09d80202407f381f000dce0195007f201ea00b280152c0d680152a09ee823b807ef015260dc801830098701e920b42415200b6401b000a9c01c28083d01710122a0151807e90204009d801b900b40015120a3b81e780c060165c0c4e0150c07e4821c009df818100ccc015060b1301ec007e1816300ff801ad007e001f4009d8015a80ca801a400ae601bf807dd01ab80d54815c0090001bf00c5a015f00b40016e009f402be007d8815840d20014e809cf01be00a80014e40ccc019140a5601e3007d40187e0ec401608085501e2a0a8c01b900c00014d609a001bc80a560151b0ef4817d007ce022e00a02014cc0a68016140e1001ef007cb0166c0c24018f007c9824000a6b015600db6014be091401d1008e8018e40ec4014b80882020800b71817b00a5c014b20a0d0213007c2015400f96018f009b881ce009b2815f00a5601c80090981ddc0834014a211b8014a009d801b800906019ac0b328149a09ab01f800a20016800c080159007b7827b40ba0015b80a4a0148e0ad401b680870017800e17818a8080401d4009c3015180ea0015540a75820e807fe0189c0d200180c07ae81b500b9a016e00b7c014760bd0020d007ab814720d520147009360222008f10146c0b2801d10099481b3808c4015600fff015a807a581c800a1701c200b40015fc08ea01e50092d0145a0f00015000816020a008e6816dc0bb1417400d2381b1808040144e0bde01860090481d5a0a8c015180c3c0144608df82300079981a280f01c14d0079801da00c780143c0a2001500097e025c80834017200bd0014340a2001af00ae6014300ccc0183c08d501ae807e9015c40f7801980078f01e0008d1818300a14014220bd001cb00972015400eee0141c07e002580096f014c80a0e014ac0a9501d0c08a0015f00d1401a40080401c2008c7016f00e1001500096781ab8083a019980d90014a0081f01cf2
  | 11 => 0xfff01800095a021c00ca201b700ea001aca0c4e0267008fd017f61030017f40acb023a00ba001a280bfa022bc0a790229008f8817ea1491018d80b4001fe00b7c01cb00bf4017e20bd0027d00bd00189c0df2018c0094802ac00ce4019500d5c017d60d23821c008ef81dc00f8001e6009c60226e0a6b017cc10e0017ca0b2981fb8097e01c8c104341e0008e981fb00ee2017c00be2018600c7802c1408e6817ba10e0019980ab0026600ae9017b40cdf81c740b81021000a2c01c2010bc0184809990223a0b1a820a00bd6017a60b1301f880c14418c013b0017a008dc02a000a560179c0ca801b000d5c025c808d9017960dc801e600a2001f700cb7018580f8a0178e0b5202568094801d4e0ec4018d808d3023000e70019600ca8019b00bf4025b0093001ae00eee0177c0a9501f500b04017780fc001c2c0af00249008cb818e412e401ad008ca01f400a4101ef00d78819440ca801f380a8c0180c0dac01764091b030c00d4a018400bb20175e0dc801f280a5a818100fff01d100924022200a3681ab00e10018000b5282760094201bfc0fc0017e8099001f100d2f017e80ca501c800a2f82550096f017420fe0019680d140219e0a2c018880ba001d880ae60238008b50190c13b00173408b381ef00d1401bd80c600189c0a25021840a7101d9d10680172808af026c00a21817240ea0018000e0701ed8097e017bc0ec40225008aa822fa0ad7018300dec018600b98021c008a781bb4108781710095a023400cb7018780b880170a0bf40283809e4017a00d74017b80b40021400bfa01b380ce401e600a1002010092d016fa140a016f8089d021360ae901d400ca801a400b24020800a56016ee0e93016ec09d8028800ac081b900b76016e60c0f0280008f7016e20f4201b78089401e800d20016dc1087816da0b9a01e7808e801f800d58016d40900024900d71016d00d200189c09fb02490088c818101002c1c200b6401fe00a80016c40b6401c560de4020e808dc016be1014019ec0886822c00aaa01b480db6016b609f0820d00bd001774101b016b008820294009ed019f00b58016aa0d9f81e38093001b00111001d10087d81e300b32816a00da4019e009e6020b4094801d880e2e016980a0501f800c97816940ca8017340b88c2e800876017a00e8c017700a290209a0c30017200ba301b0c0ad40201008c4019c0136c81848087001fe009d801b000cf0018900a8c022080af8016760d20019b009a6824000ae6016700db60166e0dc801de808e80166a0e1001c8008b80288609cd818780d80017c40b1301f80099c01bda0ec4016f8086281dd00ec401b800b2e0165609c682700085f817341170016500a0e020a009c3018100c1c81ec00b4001db8085b0164610f4016f80ab0021200b2981cb00c240163e09bc022000a050163a0f3c018f00855023a00bb0816340b1c01a400d140201808dc019600e7001b9c085081f000a66816c81104016260a8701d88084d81d400ec40195008ca022bc0ba60161c0bd00161a0bf4027600912016160e0a816140a5a821c00ab7816100b0a01a7c0a56025800a800160a10e001608084301d6009a3820100bf5816b0
  | 12 => 0xdfc822500d02019fe0b60025940e8801aa4104a01cc809bd029a00c78020600ee381af40f420229809ba019ee118001f200a20029700c2881b5811b801da00b558234409b5820e8133201ab80c60022800d9e019dc0cf001be40c210357009b101b6c106801c380ba3022700e88019d00e0401efc0c400240009ac81f8015cc019c809ab025460c0f01ef00ed001b300ce6025300b9a01c2010f401d700a05029400c1201ab80cde019b60fc0028380bd0019b210b601ff80a32027400bd0019ac10e9019aa0c0a825800b5b021780efc019a40a3b026710f8101d500cd201a400c4e02d000a050199a1554019980bfd023a00b32819940ccc028800c69824f8099601a80120c01b900af8022100ce401ea80f9601a400bd0027000b7f0198211ee01a280a5602f3a0ccc01bd80cc00197a0e6a02370098d01f40102c81e90098b824c00dce01b00120001aa00b21025d0098881e840ff001d100987025200eee01a080e82c1a040ec4028b00a2001a200ed20195c0ca802a400be501b580d8001e6c0b16821c80ae00195215fa81e0009d8024000b13024d00dc80194a0bdd824900b640194612b401a4009cf028800ca681a700db601f800ec4021a8097681b900fd201e480ad4025800b08819340ffc019320d90026800a5601e3c0fff01ab80970823a010e0019e00d5c019ec0b0183330096d81cc010bc019c80b52021800afe0191c10e001f3e0d02021780ab90191611b801d640967827000c2b81e180c8a01c0e0c94021680b4901d881123819c8096302e800af381a680dc8019d40f78425d00abc018fe101401e0009d8021500ca801f801074018f60aec8214809c001df4136001ae8095a0240e0ec4018ec0c7801c800bb082be00957018e6106801a100e07024600c4e018e00c7201fe00b6e029700952818da12fc018d80acb023e00c7801f800d7b818d20c0c822b00ba001c600f1f01b1809d802d000cb7018c80e4001a4c0d0b021080949818c21359022200948021000ad401ab00ee8018ba0d5c026980945022e00fc0018b409ab027300e88019500eee018ae0acd027900bd0019500f78018a80b1c023a60b7c01e600c54020280c2e8240009b40189e160a0189c0990020d00b8b01d880c4e01e000cba824900c06019f00ffc018900a8c027600abf019300d5481ad00de302a00098a018860e5401e840931826640e31c188010e00187e0ab8020a809ed021c01194018780990020a00ce101ab80e10018720d1402aa8097e01b2a0e4601e000b71820900ca8018680d4101d4c0c40020880925818b114ac019e0092402d600aaa01ef00c30019800c4e022000ca8018560f7681a4009fc028b00bce81c800d140184e0ccc02324091c8184a11d00201009d8022600a9f8184410e001bc00c2782058097e01f380fc00183c0a68026640e88018380c1e018360a9882d00099c01a701151018f00ae6020400dc8019500c1801d040b56823f009ea01ba01110018f0090d821c00bef821e80f3c0181e0a8e025680add019000f1e01b90090902a0c0b28018140d20018b41170020180906018c0108b01ce00999024c00b47818080f4201ce00b13022bc0a5001cd4
  | 13 => 0xffe025580a800219c11c6020d00a7e830000fd201bf80dfe01dac0c3c832a00c5b81d40122a01bf00f42025400c3901ff00f28821840e10025380a7701ccc17a001f2c0ad402c140dc8021780ec401fe00c32025280d8001bda154501bd80bf4030c00d3501d880dec01bd2105902e500a6e01e60103e021600a6c825100f0001df8124801bc60c27827000ca80281412da01bc00ac2029400f4201cc0112801c800d02031800a6501c8c119881fb00c7b027600d7101d380dda024180fc0028040a6081c54151801ba80a5f02a400cb7022640f7801e300f81024d80e5801b9e118001c800a5a830240cf301f900f3001ce00e85027d00a5781b92166ec23700a56024c00ca201e181170021c00ceb82aa80b280210c101401b840bd0024b011ee01b80107401c800c08033000a4e81da4113a01c200d5c02be00dc801b740dbc022260d52024980a4a021c016f801b6c0bb0824900cdc822e00fc001b660bfd82aa80c5701c301236025680ab002be00ccc01c200eda81b5a1248024780a4101b5611b8020d00b1302f800e8801b50107401c5c0bf3026d00bb80240012a981b480a3b027600e5b01f300da401b420da4832600b2e01cc0126001b3c0d4a026400df201b380f99025800be8827c00a5fc1b3215cc01b300c060274e0c78023700e8801cd40e10029800cb701b26113d81b240ab002b800fc001bd80ec401da00e46028500a2a81f0011fd022b00a29024200bda81c2015f001e060d23824180a26021aa0fce021000a248271a0f4b020100d8601b060f5002b500a2181c0013f601b000c2a02ac00cf601afc0d80020640ca802aa80ca801ba0145801af40a1b829900d14025200ea001b9c0bc9023e80d4a01b3d13b001b900b0a0330c0bc581ae40e4001ec0103e023d80aaa01e3e11100249c0b88025800c9901ad8102c01ad60c8d02cb00a0f82034145801ad00a68023c0106801c480f0001aca0c9182af00a8c021c00fa401f800c88826b20d6501b900f60020fa0c4e023a80af801aba16da01e900ad4025200bb0820100e5801ab20f0402d000c0601aae0f9601aac0a00836400c8281aa80e7901c200fc0023880b7001c4411b8021c009fc0267e0ca201f2c100801d100d5c023780a5601fec13e801a940a8c0237010e481ca80ea001e600b9f02e500a5001a8a10a401a880dc8025000b9b81cf80fff021c00d7282d0009f001a7e12b401a7c09ee827600f96020f00d3e01c8c0b94824d00beb01e4012e401b180a8c02f400c4e01a6c100801a6a1015826300a5001b6c0f6c024600ad4023300d0b01b28124801bfc0d3c0261009e2821c0108601cc809e102be00ddd01b900d2c01a520cc682a300c7801a4e133201b000bd9023100cc241f080e10020b20bc7427b409d981f8017d001a4009d8023000c24021c00e3e81eba0c4e022f80d1401a3610d801ba80b4002db40cb701a300d1a01a2e0e6902d000a7101b0412c00222009cf024c00d2001a240fc001a220ec4025c809cc024000f4201ae80a95025200ec401a18107401c800b6a82b980a2001a1210f401dd00ca802bc00b6701ab80e58021000f07822b809c301a06144301a0409c1827c0
  | 14 => 0x17fa022500c4e02b5e0df20254c0f0001dfa102c027f80ec401df613b0023700b3b837800e8801ea00efa01ec00fc002e500cd8023001518023e80b9a027e00d1582230154081de20ec4027d80b340276015d201ddc0b3282c6010e001dd80ff0022200dc802fd00c3c01fa41540820280f78027c00d0b01ef00fc0025c80df9836080b9401dc6150001f680c0f027b011dc023b8110401f200e46029400d650220012a201db80b25037c20d0081db411100207012c502a300b9a01e6012d702ac00b20827900f2d01da8144001da60ee002c100b1d8256813b001da00bd002fa00f9602370101281d9a0de3031680cb401d96114801e480d5302c3b0ffc024001014025f80d90027680bb801d8a1c2001d880b1302b200ceb823700ec4024c00ef102aa80dce01d7e12b401d7c0e1002f400ec401f180fff01d76113a02d000b0b81d721322026d00b0a02d800ec401f3811b801d6a0dcc82a700b6402aa0155401d640b058294011b801e1010e001d5e0cda033300c97820101266023a00d38027200cd681d541068025801078028b00c7801f9c155b01d4c0b880341a0dbd823280ea601e000ccf82ac00f3001d42169281d400b9a02ee00ccc021700f7801d3a12fc02b700af501d3613b0028b00b5b028800e2b01e401332024c00cc5029400af082304124801ef00dc802a260f5701d24100801d220e65836000aec01e3c13da01d1c0d9f82a0010b301fc80f9c022ec0cba82a0c0b1542140174001de80ae6028600f03022e0124801d0a0d9f826b80d14021c010f4021300b4003a200ef881f480e8201ddc11b8026a80ade81cfa13ce022c80be202c400d8901cf413b001e000e0c029d80cf6022bc10e601f980ad8826901141821d8102c01f2c0cf0c32a00ad581ce217a001e780d02029be0ca201d880e70027c00ec4028800ad102036166501da00d80026700dfc824900e6a01d7c0d66034f00e5801cca120c01d880b4002e200e7001db00f9d81e8411dc02a000ba6020e010ca022800ac682cb00d7a01cb814b501cb60dc8028000ac38256815cc020d00ac2026400f1801d880e58021c00f78031f80b5e01ca6126001ca40ce702bc00e2681e60115e0239a0c86026280c4801c9a15cc01ed80ab902a800d2002d000f3001d400ddd826180dec01c8e155401c8c0b9102dc00ec401d380e46021660fae8293c0b1301c8213ec022380c3c02f400c7801dd0133681d640d5c02b800aad0240010a001c740bac02922145801d880e3a01e000d4a02f780aa882080136c81f080ccc025e00d2001f741050022140e0702a300aa401d1c15d2022e00b40027600d4d02208111001c560ece825c80db601ef0126801c500a9e03a800c6301c4c0f3001e840fff028000d8001c461298021f00a99825b00e2382050110401c3e0d6602d180a968252d14a001d400b1c027600fa081c340f4f820400f42031e00a9201c2e107601c2c0ea002a8a0e3d01c280e16025200c5182bc40b6701db018cb41d700ae6025800e1c021c00f7801c1a0e1002be00ca802300106801c140a8782d000d9f81ea812c001ce00ec4025680ae901c0a13b0028b00b2e028860d7401cb010e001cb0
  | 15 => 0xfffc20001998021c00ec402aa80bfe826641680025680bfd0303610d101ff410e00256811ec035480c5a022e0144301fec0f78030c00ef881fe80ff6028800f1f02e1c0f3001fe21a94020d00bf402a800df202be011d0021000ef1034800ee50210c157001fd40bef837740f70821c010e00246012b402a680ce10208015b5826280e0702a600ec4020a01320022b00fe0037000ca802ab6128a01fbc0c6002a50151802130133201fb60de0832d00be3826c0162901fb00e460315c0ddd023541230026040eda82bf00bdf01fa619a4427600bdd82a3011b8025f810e001f9e10ca030c00e3d01f9a13ce01f980ccc040200e7002058112381f92128702a180d8c0207c126e02b980cf0034800ecb8241012fc01f860dcb82a080c3f025d419e6022680c4e02a00126001f7c10e0024000fd2036d80bcd01f761458020281170029f00f42021e81194025bc0dc1030000bc88252017e801f680bc7030c0105d825b01110020940f81029d80f9c0260013e8020d00bc2834500fd2020101200021cc107d0333c0c6c01f52145802b200bbe029c00db301f4c149101f4a13b002c700bbb0258c13b0020100bb9834001359020f81080022200dac037200d6801f3a164401ff80f30029a00da8824841128025740f2302d180ca2020a01a4001fe00bb0829900e9e82b9810e9026400da1829880e070219414ac020400d5c038400eee01f1c0f90020d0119402f800c3c01fcc1665027300c0f02d60117001f10139e01f0e0d9702ce40c2102ac01374022500d65029601053020e81434c1f020ff8033d80ba001efe121a027000f4202cca0e8801ef80f7e026820f8802bc00c5701f4b1c5601ef00c06034800d89025200f7801fd40f7802df01008021c0120c01ee40bf403600113a0235010c201ede10f4029280ca801fa41680025080b9102c960d7e82140129002580105902d000b8e02760143c01ecc0d3802ac0116701ec810bc01ec60ec403f600c0001ec214d6020a00dda02aa00f6c01ebc124802ba40e6a028f80b850232015a801fe00b8382e520ee5024d8144001eae0e8c028e80e5981f8014f2825800b7f031200e07024000f5401ea2150a830580b7c0207c11e2024c00b7a82ec00fd201f80151801e960e38028c80e700260613dc01e900b76030c011b8022f00f4801e8a0e53830f00b73020ec16c001f380f3002b200f7081f780f4202a000d5802ff80bd001fa4196e021480d1402ac00d5482490108781e720ec6030180ec401e6e13b0020d00c2103504106801f480f3601f800fff028880b65826401665025c80cde028800df2020081560020340e3d02be00c720246c11b8022b00b5f82bc011cd01e50107401e4e0f34036000b5c81e4a151801fb00ea0034800e5b01f000f2402454107ec2a300d5c01e3e177601ef00bb5028500e2e02f400f1e023a00d3882bac0d9b01ef0174001e300b52032600d3501e2c13b002280110d02a000c0601e26119c024300e1002b920ee3820e812240207c0dc802e000b4a82640149101e180b4902ac0145801e140f0c01ef0101b038b80b460232e118e01e0c0d8902be00e8bc1e0812e4025f80e0702b500bd001e02
  | 16 => 0x11fb831280d7a02ac0196e021fc0cbe831000ff002ac01680021f60f8102d4810e0021f2160a029a00d2603b1c1014023c810f8021ea1680031800cb7021e6158182a240cb58357010bc027601596021de103e0330c0e88028a41653021d80d1402d2011cd026b01443024f01068836300cae023dc16c0022c80fcd8326d10e0021c81290034800ec782ec00d2f021c21dc4022980e7c02d000fc002c7010e002274113a038100f30021b613b0021b40d5c03a8014b5021b01248022bc11b8033780d20026801518028680d02038400eb98226017a0021a2109c82f800d9e0285c1554026700f3002e8013fb0219810ce0219610d803a800c978243415cc025680f1e033400f96022c0132482b0810b302cb80e64021861b90023100c918307210ef0307010c20217e0ea802ca80f15027601b6c024180c8d035a00ea48217410bc02640139e031b00db602260150002a300fc002c900fac82370179d022200e9d839000c85828141626021600c840349c14580215c10b00215a113a035700d4a0288015e0023280f0302c7011cd02150140a02e800e93030240c7c8214a1950026100c7b02f400e8f82b50141c0214213d802c58100802200136a022200c76844400f9602448120c02136133202c480e4002274179d027d80cf002ee00fea025f013f8023c40f8e833300c6f027cc1650023280c6d8306013ef021e81284026be0fb2037380d200222414be0220812b402fd60f2d0211411b8027b410bdc38000c660210e1998024180c6482c1011d002a301086021c00e7383110109ec288017f4021000ccc034e00e70020fc14b80228012a202df00c5d0276014c802d600c5b82fa21170020f013d4020ee112502cbc0d80028ee18d0820e80c5703240114f020e41170022b0103e041d00e1c021c01332023700f4f82bd00f690259011d3028620fc002bc80c4f822001e08021d80ec4030c00e5b029a01068029400f6182bb80ec4020c614cb820c40e10039c0105f021781200023fa113a039e40ca8020ba1482029700ca802ba01260023b81680020b20fdd02b980ca802d0014ac020ac0cb102f3a15180233812c00216c0e49834500c3d820a217fe825500f42031e00e460229811b8027241194031280ca20226016f8021c00d5c031c00fcd8271811ac0231c0e3f02b6812090208a1464023880ccc03bd20e3b8276011580215414eb02d000c300207e1a40027000c2e82e200f3c02078138c025200ee0033300c2b82ac01512023b80dec02b4011cd0215811988206a105903c000ec40206612ec020640e970302012b4020601032026dc0f0a02f400c8d028bf1b6c022500c2102d000e2682834129002052117002eb80e8e0204e14ac024f00c1c838400f258204813320234013b002b080c19821c015d402a000c18035a00e1c0214015f0020f40f1e02af80f00029581470820340d0b02ca012e402880101a0202e0ec403a200ca80202a1770020280e7c02e60105d821e8117182e800fdf82ad80c0c0201e16a40201c0dc803330106802880107d021000e0a836000e73020121838021480d26033601014022901008020d0131282e500c03024a012b402a300cc302ab0
  | 17 => 0x19fcc2df00e58031e012b4024d015a8023fa10e003c000d7d0318016f8023f40dec02ff01686023f0168c0261c122f039900d7882544168002ca0102c033e60fb5823e411f402f4014ac02fd80d74023de1d88024a80e8503c0011d002c9013b0023d60fae833cc1290024b41740024900d6e03f00106803018136c823ca1437031800e2e023c6181002af00e10035e214d6023c01686028e00fa402fa80e3d02d001860024c00f540342012c90299011dc023b21151049200d62023ae14d60255011b8032a01338023a8157202d180f9982f880d5d828c01d88026e80dc80337e103e02ac015600266411ee02f781008023961998028b00de30390011418239012b40258017bc034d00d54826d0164402d900d53036400f8b82384174f0245411ee0333010e002d0014ba024c00e100334a140a0289012fc024cc0f848406c0e5b024701d4e024600ff602f400f810236c11b8032c41248036d80dec0295818f0023640f3002f30117902a781332026a010300360010878235a189c024180d4103fc013b00235413680235214b5031800d3e02860166502df00d3c82f10108d8268818c002346101b036d80d3982e2317d0028500e460310014ac0249013b002400140a038700d350233614900233411160444011130233012c002a3c0f6502ee80f180232a1db5023280e6a02ee010a7030601194026e211598360810e0023dc17a0029400d2a838401077025d8130b028201275030900d59c24001a2802b980f0c032ae0f570230c17a00230a1194037380d2302e2016f8023040d21830c017f40266011820269a0f5003cf00ece8280015ea022f81059031600f4c8249015f0029f412a6033000dec022ee189c027f00d89033e01060829e81176022e613b00325010e0022e21998023a00d14045c01014022dc11700261013b0032601068023ec1458029d00d0f82e7010e482a801986023a0103e02e680d7102d481950024180d0b035a01312825f8116402a00115d037b00d08022be18e2024d8120002e5011ee022b8115e029ac0f3083c000d03823701b9c025680da4032a0116402be0149102490104282e380f9c02886143c022a40fc003c54111a822a013e00229e123602e280d68024b4189c036000db6031e00f228237015cc022921360031f80cf602b981650023a00cf4834c016260228812bd022860f6dc3c000ed00267217e8022800f8a033fe0f1802ae0114002ade102c030f00e22022761e64822740ceb82df0122a02b5012b4027600f11036d80f81024001590022681008037200fc00226413380251416e3034800d4a024401412029400ce2831aa12840232814ac02880104502fd00d8002f401866822500cde02dc0120c0224c1680023101015843d00d4a0238015a8028140f6f02f80111d8256812960291c112c030000ddd0223a1a04024180d5c038e0106802be0111c02232109702d98124e024dc166c0222c0cd083cc010068271012000222613b00315c0d9b022221b90028f80dfe02f400f960221c1665029400fff02d780cc902a6213e8028b00f078384013fb02210110a023a00ee703f000cc48220a1953c234010bc02d601110022041104028d4
  | 18 => 0x13fb026d0130202f3a14ac03a000e3e825fa1ffe025f80eb203480130802fd012fc02970126803bb8111602e401626028380ee803cc011c8827401a0d026ac14c4834500f57025e2191a034200eb2038401092029581950025da1464032780ec40313817fe827900ea0039c01828825d012ea025ce113a045441038028141a40027d8110403720108782b30151802d5412da032580e28025be1f80028b00f78039e412fc02d4812de02c16118003248119e825b21ac30292811b803c60107d025ac12d8027001545044100e8802760184802f400e1d8393015a8025a018ae0259e113a032280e1a83a80178e025980efa0365615d202594159002670123983c3010e00258e189c02af0117483210119b8287812c6030181325c3bb80e11825821ee1026e80e1003940106802fd016650266413560348013680268017a0025740e0b84380122a02bf812ba02ca013b0034000e08826441e7802e800e07031e0105d827a8195002ac014ac036080e0402cdc15d2026281008031d0151802990154502760105684ad00edf026641838025501170035ee15000254c139802f40117d831b80f1802d001ccb025440ec403990129a82cb815600253e104c0375010c502824175202a900f4203e001048825f8150fc25321a28034800df20268017bc030f00e5803dc0127502528165c0264c104183188105d82c941d8802b500dec03180155402d0012900251a1167040980e580288018f00251412360317011fb825f815f0033001037033900f30027101c20025080fe403bc6111002e0412840250212f683f0010aa0273c1776024fc0dde83b401572024f813b0024f615a80356c0ddb82b3217fa02e800e6a033c0113a027d01d10028501150833000dd702c4c158c02d000dd5835521626024e015d2024de127c040200e3d024da1923024d811b803840101e82838126c032dc1360036b00fcc024ce19ec024cc0ea9032e012fc032a013f5024c6116b03108108f025231c47026700dc8049201014024bc126002d0015cc034f00e40024b618d082c1011700330011cd024b01614025bc100d03cf00fa082c041950028080dbf032a016500256813e1824a2121683d080e2e02d8017a00249c107d03660112b02a30150002bec1002830c80e4002ac0210f02ac00db6030c00fff02be012480258013b0034d0139e0248616f8027600db184380126d8248014640247e13320354010e00247a16da02bc80ec4038ac0ff482c0015f002670139e030980daa02d4a1b040246c0e1003480149102468123602dc010fb044100da582530181e02460140a032a0113a0256815f002ba4110d037800da1025201b20026880d9f83482145803378122a0244e10bc0334010590298019c8025680d9b03a2011640244417a0024421653034680d980243e152a034500d96834e0122a0250017c402a001228030480e0702e68177e025080ed603e8013080252012180242a1275039f00f840262016ed828d4115e0303012e342950132002c5e0fce038e00d8a8241a21c0024180e10030200fca82b50155402940117f8333011b802760150e0240c0f780421e10e7825b012fc0240612f3037000ec4026d4
  | 19 => 0x17fe835580f000297c175a032a0129003b6012c002b181b00028ec117c83d000efb831a61c56027f00fd203540184802b9815a802a5412b8845780ef702da018f0027e411f7037201626028c8199e033d81172038400ef28283f20b2030000ef103f60116e82fd013ec027d218288370011ee029a0193d028b010500498013ec02a3013e6027c614eb041a01110027c21aca037380ee803500116402d701a0d027ba13b0034f811b8032a01d18027b40ee3839621740027b013da02d60115d03f900ee082f401c20027a815cc03840120c02878151802f94139084578103e0279e1e060279c0f5d03700155402f88157b027961275039c011d302d4019ac02df00f42049bc114f0288016b0029041950034b80ed302860190f839900fff034b013ec0278017c402b2014d6039140f600318018ba027780ecd04280159d82774195002940132203f30115e0276e17d10276c11c103cf0141903180143102f4c113d834880efac29c42664027600ec40348012de0364014d002d00127503a7012fc0275616f80275410e0045c014b5028c817760274e14ac03c000f3002814189c02f28101a038c613b002b3418b402a541398837b00eb80381c1a7802ba40eb6834501626027381680027361291044400f4b028001d1002cd012fc03440120c028601540830ae1518038700eaf02ac01b90028380ead84380135182ef8139202d00111e0360017a00271a1aa9027180ea90438011cd02cb0138c027e417a4c3e280ea602a1c1c0e02ee00f7803410124f827d01ab802ca012b4034080ea182ed41bf2027d812000385e148202958138002a90135604d800e9d026f618b482ae4118b033f015cc026f0156002ebc11b803bb80f8102c801d88028b00fc0033e0120c03330186002814133203600122a026de16b202ee00e9284cc8140a027b8136e026d617a0033c80e8f828f01d1002e980e8e042001260026cc1758026ca13830381010a40303216a4026c4105d833b017d00302016da027c011aa03e100e86828801c2002d9011700398010f0826b415000354012c5033980e82026ae210f028c8110883390122282e6814ac029ac10e984030129002d001998026a00e7c03de0135c0269c15fa827b4189c035700fd202f401688030c00e77837c212b5826901b000276010df03f000e7482e441a4782c100e730366016260268414400268217e8045600f9602760167a0267c11fb83c90120c0278814df032a011b80369011d0029741e84026700e6a0378e10d1034e015180266a120483570114c026661ea0027c00f4b03ff012f302d00133202e80142e037740e628265a1806031e01074033201260026541923028a4129683a800e5e0301818100264c101583edd19e24276014400270c118003d500ec402bc01d058264012fc0372010bc0263c15f0030c011ee037400ebe026361ae8030000e53832f014580345015540279c1324032e811310262a1ab8026280f1e04e0010b18292013140273016e3032d811b8029a0182c02dc00e4a832d012fc02c8819980261610aa83b880f9c02db41d10026100e460360014040260c14a482f4011d7843800ed00260616340273013b003a80
  | 20 => 0x1ff802d48141c03800126002dd81770039c01518037f8103e02be01d88029f413b003ca216860357014fa029ee1259041e8140a029ea1c9082c701050051601500029e414f402ac0191a03e30107402fe01a40032401128037d01554029d820e8029d6124e839c01023032341b20034800fae03ffc16e302d1014e802c101680048000fab02d921ddc029c412cf03fc014d6029c016a40321c124403c54125e82d901fa402aa81086037a0137103c10169f82cf415cc0379814ac02ac01c00029ac0fa084b0014a0029a814d602fa0181e043800fd4429a21e64831f811dc0396012360299c1a2802b80157204a580f99031ec184802b20108f037701d1002990173402d60122f0429010d1032001a040298812b403c06122b829841b00036ea14eb037581008030201ffe031e00f8e8375013740369015cc0297614c803e6412ab029d91e84029700f8a04c8013da02b5018600296a18858373811c402966182c035d00f85841d0146d032a018e40295e121a037280ff003408216602b9812b40372016ae82a3015a802f40140a84b90107402a1c181e02e8c156003b80135d8294816650318c132403f000f7982a3023b8029400f780438016f80318014a002a241356036f81341033c01a2082a300f738474013fb02c6817a002a0017a003b8410e002a5419c803ac8102c036e01201829241dc70292217a003e58104a0331a180202b980f6a844401734029f8148e02c4c13b0041d011a0029121d1f82af0127e0390012b40320015f00360014eb03cf00fd2029062220029040fff036b014f58313818ae02ee012a603b10127502b741c20028f812090474c11ec82cb8147c02a0017fa03e801128028ee1acc032dc0f5883690195002a28189c02ca611e583b1c0f5583f001b12028e00f5403ba0157e028dc1998028da1329046e00f51028d61a0802eb015cc03e9013cc82a40146a030fc1474037541008029c4224703090103e0402011d7830f01560028c2145703ef81518028be1a40028bc107d043d0131a02e9016bc02b2c1569039000f4382c701f00030d80fc003ffc12de02a30187802e801312836381125030cc1b48429701170036301ab3828a01452029dc12b405a000f3a82ad0196e02898124803620150a82f4016038330015cc036180fd202e601c8c029580f3483a9a1303833301a4002f4011bb83608139e028821e21c2e500f9c040e011b802998163802ba41ab803a800f2d0287617a0033900fc004380139e02c281c56029401324035e81158030841950028680f2703c0017a002f341434028621626046e00f240285e1ddc0285c122d03ae012ed02a30142e03a20127503dc01053028521ff802ac01320038e011a30306016800284a12e583d80122402c52178402bf80f198461417d00284015840283e160a035a80ff002e001ffe032a00f15037801260029581c2002832137f03c800f960381c1776031e00f810384016ad02a5815c9029401420042d81074028221a940282013b0042a012b40281c15180302412cf03a8011340298020d0028140fc0039c0136f83720140a0280e133203e281332029441d10028080f780402012f30280415b583570
  | 21 => 0x17fd03250160202bfe17220422c11cd02bfa1fe0034c8118204280141902bf41dbec3240170203d80107a0391819a602bec14d003f7a18c902be815f602e8c13924510010fb02d00227402fe813c203de015fc02cb015f00367e15cc04308111003336237002f4010e003a701540834981b6c02bce132b03c90151802fd01b6c0321011b804ec0132782e6815e402dc01ec203a5811ee02bbe1bba03480110d04980148202fa01a4c02ca01320845781440034741c5602cb8106203a401944031f0199802baa1680048a810ec02ba61f2c02ba413a7043a4158882f0815d204380131603b1c105a82b9a249002b9812b403a2013128372019bc02df016e304b00145802b8e196e02c701054845c0177002f88179d02eec16e303c001051834401de2037b0113a03ede15d202b7c1e6002d001626039f8104d036d81c70032c410bc03f60196e02b70173402b6e15c405550104882b6a1b3002ca015840452012fd82d001789834141569039d8145802dfc203602f5810e00413a15ae03ba0162f02b5613b0039c8138302eb425c802b50110404560142e02b4c15a803180186f03e9010e0032a01b90035c41309839b0159482b401d8802b3e12ec0480011b8033e41b12031e0103503e761a4002b3416f802b3214f304c801032031601b5f02c5816e303c00143e82b2818c0034e614ac04010102d82c14237003480102c03e2013b0033c01762832a0173403978136802c4c192802b1410b3059bb16e302bf017a002be0189c03968127802d001fe7833a810230396012d383a3019e002bd415f503e281020036001ce002afc101e83ca01b6c02d9019980312012cc844d010e002af21bda02c88163804740138602aec1578037c814208418011fd02bc0210f02ae4119403930189c03548168002ade144a041d0134d031001ad602ec8101104a4012be82d281c2002ba4191103db0100e02ace1b9003ae0100c83dda149c42be01ae202ac617a003b10114f03840203f02c40100804140167a02abc156002aba140a04ce0144002fa218f002d48133b038f014b5031e0172803a2012ad03e40108002b90276002b98107403da612a98357016c8030c017a0038d8133202a9e1be402df013b004440151802a98168002e80174f846b00ff782d241b9c03318113a038c0155402a8c1e6482a8a13f383c000ff303a8018d402a840ff1846001ae503180196202b5c1298049200fee82b501cf2030901320038a016f802a74153c0352817bc041d00fea02a6e1ddc02a6c105904800151803720181b02a66128d83888174002cb01c0e02a6012fc049bc128a0307016f802ba417e8038780fe102a561f48037b00fdf83b40148682a501aca0381c128303ed00fdc8348e1d8802b20122403860163b02bc016ed82bd416b244e000fd802e201a9402c88144003d0a16bc02b08151e032ac133903cd0114c03040258a02a300fd203a20127503600183002b5015180430814ac02a261a40033000fcd8438014cb82b5016da02a1e1c0e0382810c502d641a5e034500fc904ba0126a82a14195002ec2146783a30120c0327c1ddc02b200fc483ba017bb032a0171002b8012638492010a402a02
  | 22 => 0x17fa04c88146a02efc1e1402ee016c803d501590035d8180c03bb815690426c113b83070296a03228113a03d4014190372018e883780176103d3815f002f801d88030a813b00551416a402de0186002ee0181e04d001132832ea1f3b03708113103d2016f802dd41e6002f3416388423814ac041e01abe03048112c83d1019d702dc81e0002dc614eb051001129835281ec203570149a0421e140402fd016e0036e41c2003f00112502db6269182db41123845c017fa036d816da031e014c8043d017a002daa1c9803480111f04ec01500034301b6c02da21b51040b0111c02d9e1ea0038ac1275041ea1563031c81b6c0342013f283cc8120c036b42116c2e681518044a01a9402e6817e802d8a168005ca0111302ec01a9402e801540842601be402ff818ae03a3814ac03ca8110e83400227402e5013710438013e483b101a1002d72160a03c98147602f1c1ffe03900110884e00154c82e68189c02d661b900419c119702d6220bb0396011040474013da030181ef003480154503e70137403ba01a7802e9810ff841821c27833d016aa02d4e157004890144002d4a249002e3815cc03c6013cf82d4416a403e40169284f6810f802e9c1fd402d3c136804020153603830188702e2015a804b00162602f401d4e02e6810f204e9c176102ec017a0031501afb83c3810ef038001d8803630116703c301770c2d2022e002d1e13be0413411b8036241f2c03720119403c2017b503138187382df0193004830115802f801b2703090144904d80173402d08180c037f2147403f00135002e4426ec82d001236041a013b00402017e802ea4151804100144002fac1e3002e50126c04ec015cc02cf0198603600199803be810d882cea1c2003e581344040e6168482ce41b0002ce216260448010d4035dc1ffe02cdc10d283de01d8803058166e02ee014c80573010cf838401d1002cd0156003bc0145802ccc1e64835c4150183bb8125a02dac1f800333011d30451016530384017a00303c166c0414014e382d251fa402cb8113a05280139082cb4165c02f641e840444014a002cae1a16035a010c083dc014f2836001d40030c0138984050116703776237002ca010bc04440177602f0818780341a14eb04770120c02d6c1c4282c94171003b70174003450164a0357c137f049f010b483004245402c88113a03de018f0037b018d802c82166983b581584032e01c5402d7810ae857c014dc02c78198002ee0176103b4810ab82e001f7c0444012b403f00137102d481ab802c6a190c841f010a70354c19ec0307813b0043c01a9402db8181202d9c14ac04710130802c5a1ef002c5814b5045ac1366832b0174003534157e83e8011160306027b4032a0109c83b10168f035281626032a0135f83ffc15f002c421dc402d6012fc049a014820309c1a0d02c3a18f604b00109502c361b90037801093841a018b402c301d8802d60152a03ae81090843801e1682d00108f03ae0182882c2419500348015c784cc8108c02e2019c20327013dd03cc0162602c181c2003738188003ac8108782db422e002c10108604920134703d08160802c0a14a784328180c02d001be782e68110404680
  | 23 => 0x1fff0346812000690015d2030f0195002ffa1b1203ff8149402ff6222003b94141783ff0196e036d01cd402fee14f90492011f883f0022b002fe811f7041e0192f037201ab803a8017a005280139e02fde1bf202fdc1a0d0452a16710314819ec03c0014ee8510011ef82fd22a8102fd012a203fc01a400396017e803384189c047d81584036a01be402fc411e984f7017d0032a01ddc034fe1b9003fa81275032501de2041a012900492015a802fb42010031741aa4044b012fc0393c1f2c02fac11e084ad01c2783408195002fa614d9852e01650030841f800309016c80438016ce0367019d28392416530420011d90334c27600322811d784ec0171183b1817ca03900162603f681569030d022d9431b0168004c2014cb82f8417c402f821de204ed011d002f7e1bba046e0124803f501ab803138210f02f7614c483f4811cb8414022e002f7013320492018f0030701cc803084176104bf011c7033c01e098363015570444017610305818c003bb817bc0465015180360023dc02f581236048401665038d019ab82f5216f284500187802f4e1b9e02f4c11bc8524417bb03e5817a602f461c2f44150129002f4227b003b1011b8041a014ac030181f8003b4016260492011b5038ac1d8803078144003ef01b9c030601c56032dc14a505d0011b082f2a1d8802f2816c8046e617a003378179403c0019d703ed81242035e02442030c011aa83ed01842038881c0e031ec15a8049f015fa82f121e84035d012a205340149702f0c1a4002f0a1ef003eb8130802f061d8803b10134404e0017f4030181c440312015700424014280406c1ffe03348119d03ea018b103960177c02ff416c405460119a0303c24c002eec152103e90177002ee81b6c041a6148583e8812ab03330266403378141c04780148203840177002fd015f9047801734031601f6e82ed412f3051001a28030f0176a02ece189c04a581209038401d4c03a20118b04360153f02ec4249002ec21aca03e5812300381c1b4a035701186845601d8802eb8175e03300182884ad0120c02eb2210f0357015cc0474015540325019980380415e284370140402ea620d002ea41200041401702848001d8802e9e159a0405014fd02f8021c002e9811ee05502165002e94174c039c01b3f040b011ee0315c1d81037e015600477015d382fc81bfc02e8616030510c1171837d41fe002e80130e03e001e8402f68193682e7a15cc051601266035201b2003600162604322168602e701aa0037bc1451041d012c902ed72a3003510116704020144d83d041734030001a940430814e2037201ce002e5c12750558015bd02e5819230300c185d03fc01635c2f4021e803798115e044c01443034f01d100325e15b584380115b03a802220031e0120003db01c4702e4017220384016260507011cd02e3a1fa402e3819bc03da0143882e341a3b83ff0166704680122402e2e207c02f4012480488418d803b10195002e2614318400014c7035e2219782e20114c049e015d2035701a7002e1a1b3f04b00125a02f401ae803f60114783d7018b4031a81e2a02e0e171403d6811b8037441cd402e0811ca057c01a4002e0418f002e02
  | 24 => 0x1ef8432001c5c03300190c0501012be836902274031f81680056d616f8034a818fc03bf41a280429817a0031ee2664035d012b8842901768847b018f60330c16c0052801677032532760034e0142e0558015d2031dc1b0a839001fa40427812b1031d61d1803bd0156004e3418288333020e803a2015cb04c0012ac83bc42328031c8138c0450020bb031c41b480330018ce0568812a803cc01d0a0339017e804250187e03b101f1403dc215c08424812a3831b2273c03c0012a204aae192f03ba01ae8031aa1ab80460017a0032a01f7583288129d863c0187c831a01a040357c1b2004cc815480319a206703b8814520422016f803b6021c0031921a4704218129603de021400361813b90479a1bf30334018c6038a015ab858a412918384026d90318019980444015a8032a018c003f4817340550014040360022c803174128b841f01b9c03b581cf20316e15a1041e81a2803d4021c0031681287055ec168f032a01d64031621d880480012fc0315e22d6047701282841d01725034501dac0324c1b9004b9012fc03e281ff803528127e04b4019ec0314c1abc83900189c051a816c8031461cc403144181e04920188e838501b0003b1c16a4041a812768313a2f3a03288127504ec01650040b0189c0397217db0471816260312e1cb603288168004ec01b46831281b6c033601c0e04b00137403122207c03d08126c04e00189c034f01d880311a17070438012e4043801f1a83408141c043801cb3033b81f80032dc164205ac012648310a1eb403d8016e3043801573831041ccb03fa81c71c43b01260030fe2760030fc125e8514016f803de0187e031e01729041481950039602454030f0125a051601650037f01878033901b9904cc8140a030e620d003ab01255843601a94030e01ffe037e0162604740145f83d081e96030d81680048801ab3832a0186c030d21a2806030124e0364e1eed030cc15f9044401a40030c8186604020155784b281284c37c029ac030c0136804100155403c8c2208030ba16da040f817340322c1c7003c601320054b4196e0360819800339c1d88040e81240830aa212283cc013b004a40174c030a41e84031b017fe84830156003de01e84032d0123a84ec01b6c037901a5b03096154284dd012378309224d003240180c0462e16f8034c419c8045c016c3842f01233030862760034f814d0040b0186783f0018420307e162605070176a0307a21c003318122d04da01848031601ccb030721e0804098122a040201c4603c90122884cda16b48306821c00342c166c0408813d403a14233103a2012b404080196e0305c18300305a1d8805f1012fc030561c380313815c305000176e831381af4039fc17220459014b80318024900333012b4045c6151f842601950034b0180f84380196e0315c238c0303c121684d40169e030381c0e039c019590479012c0034e61f3e039d814ac040401515038401f890302a17e804980120f041641ea0030241287047732370031001812030fc150e04d101290037002373033d815a8046201665031c01b9003cc0174f8457812060300e239a0381c15a80401017bb039a81a0d032a0181004410159f03002
  | 25 => 0x1bfc8546019bc033fe1e5a03b70137e853401860035281c2f0354021e80540013fb033f221aa03e5815960562016b9033ec1f38034d41ab804780184803e4c22bd835701437049201f0203c9019f203cc016b205e741372837e425800363017580452017a0033d41f14047401920845181482034bc2958033cc163804ce01849844101a73035ac16a784f0018ae033c226b2037c8140a052e01ce003b1019e0033ba1d2e04ac0136503e001e3003e1014eb04b601911034982814033ae169d044e81491042f7232803b10152a0510c1b27033a419d4033a21d88052b0135c0349c20b403858173d055801a40034e01b00041a0169284d8417a0034f02d0c034981356046e0168f04ec01bf48348019d7044b817340392622900338414640599419e6033801be403c1e1b120480015180337a2454045c01614044a01761033741ef00377418f206180140a03dbc1e060336c1348846e021c0033681e2a034801b9005250134583ac021f60336017fa04c4017ca0335c1d70043801950049f013410366c277503ab0133f8474018e2840201c20035a01a7f04a24191a03610201c03348133b061a017df037f81cd4c33421f410445815fc0373c1dea03ff013b004e001a5e03a9021c003336176104890133383d742c1403330133204aa01bf90332c1ab803a8017fe85be0132f033261ddc03b101e60044301939835701bba03d5c165e0502813e00340026ac03b1014ac049d6199803f74198c036241aa40441816fe03a60245e0340813b0059401950033081d400348c1ad3049bc1321837b023ee04620139e047e0181e034c0236b832fa1b6c043f814e203d2c1dc0032f4131b85ac01dca03b101a94032ee164905a001770032ea22a8833d816ec04620164583a301b9003f361c0e049881440034bc2a000342013f8043d017d9040b01c5c044a0163e843c816e3032d220f0032d015cc05d8a163b032cc1bd8032ca1ffe04d8013860342c21dbc40201383045c01dc4037681e840348017a0053201398048241fc2032b81305043a01d88032b41fb0035701895054481482032ae1f8003de016d10507017c2832a8195603ccc19600465012fd836942caa832a0168004d4016f803cc01b000329a17bb049201b9c034e020280381c12f785100188583b281b6c0328e1a940474012f4835942814041a013b004b0016e3033881e60039c019668460013d4045c01ffe0327c17a0045601fa403278193e0327616148666014ac033f420b20327016b6048a019440326c1c2003f4817a48510012e703d40254c0326412e5848d21b9003c781ce00325e181e0432816ad0325a224703ac8140a050a01606836401ab8036f022e004cc81368033401f2c03f60137104cc017958335826640354c15ff84308159003f0021bc034f813560489e1a6a03f001920039c0178e0507012d503236276003330176e842f01ae203408191a0450019050488412d08322a25f8033a8160b0492015f1840201d400338418bb8540016920321e1d4203300150a860e01af403218190e032161a55042c8162603940236b841d01356042c015e70345022e00320a17778485013ce040f8202803c00135f046e0
  | 26 => 0x27f603870144004c801c6203a302010037741bc605dd8143d038e01f8003db0184b047f01a28035f01ffe046e01d8804a4014b8037842b98035e8143705c801795843801f2c03a141a94047d81bd8035de22200391814b5056401941043801aee035d61f0204dcc146dc384028b0048a814ac047c019c203720264903eca193984d70142b0408c2140035c417100555020be035c01ae2035be18e20630016ae838f42490035b81b75047a01ae8036d81c20040741a0904fb014220428025bc03a98142084ba01ae5042f0218403780177984b001827035a2295804020141c0619a18480359c1ad00359a232804bf0153603de02300045901417851c019f98359020340358e189c04d6419500404421840369017a0047601d3e841001d05835821ae505e8014ac0357e23e00357c18bb8567f1a5e035781abe05100199804748140b835722f3a0357016ec0498019440425c1bd803b3a190c85ca0180c035662178036601405855801e840398821c0038401c0e04a10140283d0021660400814010510c175683e7028b00355219da8471813fe03ffc21c503cf015180471021c0037b01aa60396c1ab005fa015330354223b8036a8195005a00174c0353c1cde843081b1204b0017610366c25680353415cc052441b9c049201a9a0352e181e04c9017f1037002aa803a0813ef05520189c036401a9403fc0225484cc8157e0351e222003fc016c804a4018e70351822bc0360018100510013e784ec022640399013e604ec02028036a01bc00350a18df8582815ba03de62553036781950046b01af28350021c003f9c17300541813de836002814041a013dd046a0172c83f901d88034f220360469818b40381c1ee603c00156906b4018d0836d81b9c039c01bcf0468816b0034e2266403f78145204c20189c03c702370035d01a5e04f6813d1041a22568034d413cf84670213d839a81ca403c60181005b201491034ca210c035e81b48051401944038e01a64041e81a4b05080145e037202aa8034bc14fd04ce01c5c03f481c8c035a0171084c2c195003f002226034b0159605a00170d0359820e803d081db50463814ac034a61ebc052d413bd84e2019f6837781fa40349e1d180473413ba83f242922034981440050401ba5035f81a4c034921a5e4666017460396020d00348c188584610193d440201dc703f0c16fb8460817a0034822fd00357013b004bde16f803f001a4003fc01a0404ef819500388c213c83660170b85730196e036401a3a0346e1e8405a0013a88346a241803ee814be04a401a4003464224703cc019d70483013a4048001e920387013a284baa1ee10345821c003456185d05a0014430357026c003bd01998045c016e3039181b9003ec41c2004b90139b0344624c0037681399857801dc4041d01c56035a016dc045a81b000362420b203438142e0666018b103f001bd8036001e84047b013920388e266403ea015600459018768393020b203ba017a004b5c138d842a82274038e8165c045801d880341c20d00341a186f06000140a0352021780341418c004b421f0f834101a0a0473416c7045681384841402b6b036d81383048c016c383e701dd003402
  | 27 => 0x1ffe045c01c0203d20188004f501935043802616037f8189c05d00187c837f42400037f220b2054e814fa038e020a604ce01641050801a3883d0825f80396c1cd584ec015f00431424ea037e014f405ca0239a038e01bf003d3e1a310597017f4037d6235e839c01923051601d10045201bea042fc186b056681599037ca32a0038b8176104a60194404544210f03fc01bc804c80191a03ac0227403cd817e8060e41a2203b101bde03c0c1f800574814e3838f42bf5042d814e204a401be4037ac2490037aa1c4d05070162605580207c037a414dd84c802139039a822bc03a2018560612016c80391022ce04380190805a001852839181bcc045061f0005100167a0378e2aa8038b814d4854c01a0b842a81d40038ac1d880503c1e0f03bd425da0378014d0058e0191a03f701ef003c9020b2049f81590037762808046e01560055501ae2039f0252003f601841049e815690428425b483bb817c404ce01d1f03c781d88037621b510753815ea0375e2052039001b12049d021c0039401e030426c1836849c8153f0445b2b980375014be05e8e1833046501fb00374a1b3f04bf019cb0374624180420016a405e801f41037401ba203840217804fd414b683850258004890156005440182883b80241b038401ac304e3017ac0457823700393015a8051e01f1d03f101ddc03a2018218585014ad83c302d96c38101a9404980181e0371c1b90054001b1204fa016920384028b003990195004c001ab3842181ffe03a5c1a0805d0018c90381422740370814a305fac1b90037041b840370223ee0535814a003ee026640444c15600495019c8036f8264003c00180c85190163b044e8239a041a0151804ba01f2c03a3820e8036ea1d88057f0149703f00200c036e4199c85b001b1203be81b720431a180204c001950039d03138037c81491049201b4684b601b6c036d21a9484f381a28036ce24c003c0c148c868a019b1838681ffe03ea01ccb049081524037b024b6041b81c0e0523e18f0036bc20e8036ba1b6c05a001518041ac22a883fc0148384ec025c8036b01b5a036ae17ed05f10148083e8025f8039f0189c048e019d7037b023a0041941d8804b00147c03f00266403e70154504eea199b04a981d1c0378c1b58048c81b00037b4269183690147606ae017df0368c1d88039001ec305a001764039cc1fd4041701471848b01b6483e5025c803e581a16048a8159004164276003780146d04eb61f02037b01cb0044401cd205730146a0366e24650366c1c20048901984839581dd0043921834c66601465836622c4c038401464048801c0e04ad01d7a8365a1ab8048781a9403e2021e803654159f061801d10036501f200364e1dab04ad0145c83a8424f184aa0145b04f2018f00384020a003de01fc004e6814e20411c22740363c1638052c01e96036381e3c0363617b885ca0174003632252d040501a04052e017b503f3c1b1804380196684838151803720333003624168484b001ab3845301b1203de017ae05564193f83b1021de0373818c005e8017aa837001d53836121f9b05280180c036fc1f8e040e014448524420d003608207c0360617a384ec0150004d80
  | 28 => 0x1df885ad817760459c21da039fc16650599425f8043801cfe03bac195c8630015bb847c028ee039f01a1604d401bba039ec2130047ee1d010582815b7039e62df0045601680054601c8c045781f62039de1e3e04d281a0d03b102436042f017b207500194e83ac81cec03e8223a984d181962039ce25bc04bf0176104d101bbac421025f803c601947857c015a9845542fa0039c016da053201e5a039bc1f4e842001b1205fe816260438021b0039b41dd0055a01e84039b01e600453c193d05f00182883bc42ffd039a8163804ce01f8004ad01cd4039a21c6c85b681b6c044c021a20399c161d05c401cb603c3027b403996217805190159783992254c04f2016260532e1a400398c2298044401ef004cb8164404d80246f8398416e3057c023dc03b101f800397e1b2e0672018a80397a23fa03ae019e004ca01924848002184049681bda055c8158a03a9c30510396c1588857c01d88044e81e00041a0191d84ec01c0e03b142c4c03c78189c06540191a0395c1cb003aa4205805f10162603dcc217804734195004ea01ff803cc0257a0394e1a8604c68157c84ec0276004200157b056061e1b03a3820d0039421c8685bb016c80393e288604ad01ab3850a01ad603a301c9e047b81ca8052ac157383ee92d0c03930172205e801905044a01fe00392a1c2004c3821c00392623700392415f006ee81c2d841501c920391e207c05340156a83a802db404740156904c201afd03c282250041401e84054b015ea04800214e03c78190c84f00219a83d781eed03e4019d70690015618390227ec0390019aa0525e1c8c03b102370044641ab804bf8165c041202cd483a20160b04e601b9c04e7820a0041a018e9052441b0003c5423a004110155705b201b3c038e41ed9838e2295804f801626038de2132046e0168006ae01c7a038d8239a038d618de851d01860044342824838d0174604e601ddc044001c68038ca1c2006db01797038c6261003df8198f04ec01c47039d01fa40516018d404e0015d503d242ec2038b81a28051f61a40044101d8803b401b7d05680198603de027d0039a8154085ac01fba838a81c5603c0c1ffe055141734044c0256804980153c04b8018c603a182be00389a1a8b052801539043ec2370040b016e3051c2210f038901e0003a801f8005df8153483a1427d803a98197405e8018bb840201c4404a401c63851a8183c0387e27b403b88152e84d801cb60502821d20396c18b484b481be1c38722aa00387015f00654019ec042f01d8804080217c84b3815270386623b9843b0183004fe01f02038602568039c018aa05d701522845fe234603858152105a002220038541fe783cb41d6d05d18151e0438020de0384c1bd80515a1a658384820d3046201a9b04b0816440384231fb44ad0161404b00196e043801c20039e41e3c05be01950038362418038341513867801d1003b3820e80393c1d8804ae81a4003d50232804938150f0512618918403021c0038221baf84ad816fe04d342bc00396015a804ad01fa4039181c0e04176197506db0150783a0028b0039001e8404ac01a160380c1e64847401cd405580158403806276003c60158405550
  | 29 => 0x2ffa03c0019bc050001cb604ad02086840a41de2063001bf903bf6230003cf0167b87500216c03d181dfa040ce227404fe81678845ea2a30047e81a94054601a3583be429a003be21d8805dd816f804a5a22f204b00171004fd021c003bd822bc040c21df805fd01a4003bd22b9803d081aee066801b1203bcc1de8047c41c0984fb819a4046e0319683bc4166984fb01dc405a001de203d5c1a24056541d8803bba2ec203bb8166505fa01a208438021480474022e005700166203bae25300516019980563a1d8803ba823dc03ba61c8c05b0017bb04a402b3083ba0181e04f80241803b9c1dd0045601bf306ae017340442024c003c901c5605e801ce183ca028860477c1b0404f68165483b8a2d0004578178e056061c2304e301dc403b8223dc04f581aca03c7c27b403b7c1758074401e96040181ef003d801f4105b68198003b72268204bf0164a056a01a01046e029d183c901bdc851f016470474c27d003e10185405820262503b601fa4049801b1205f1016c803b5a285f040c820100516019f683b541dac047341f5d06250163e043802f4003cd8163c84f101fe0049a0210c03b4619ef855501c0e04a4027b003d681638066fc1b9003c7823b803b3a2166052001a9403de0258085160163384ef01cb303c28250e03b2e1da406618163084cc8250803e5816b605ca01f1703b24212c43b22207c05eb01b0003cdc258403b1c1c7a0577f1d10043901d8e0510c1b5804fe4162783b123a2003fa8162604ec019d7046e02058048001baf85a301a9403d2c227403b041b90065401df1040681ffe03afe203605a00161e83d002814046c8161d0604020d003af4237003c001e8405100175205100255303aec1618855e024ea03e7021c003ae619c586b0c161583ae226e2043501d1c04e8019c2043d0222004a401fa404e78176a03ad62958041f4160f861801c84846981fd403ace1a94051901ff803bc42db403c60160b0654019b7844941ef00405623b805730168c04020276004980160684e501b8a03ab82664047401d6184e48180c048e6260603bb81ab8054ce1ed803d501d5803aaa1b8287e0015ff03aa6264803e281c2004e30217803c281e840465c1d18054b417b5043002dc303be815f904e201ae8046502713843801c65852801a5e03f1c222e042f0168006bc41b7383a88201003ba0237004e0815f183e042d52848a815f0060001b1203fd8232803a7a1b6c054801914048d8241803f0015eb84df0273c042d0209403a6e199105d9015e883d902a3003a681e8405ca01a7f03a641e60052d41ccb052b016b003b802cca03a5c1b90054001b5d049201ef003b4c1986864001a4303a5225c8043801734060e0202803a4c1f9c83bd020df04db815db042a0256804a1015d9854321d0584280288003dbc197c04da816ad04c802a8a0429015d504da01fc983ba01f8003a3222830652817d603b7c246c03a2c1a31058c01b4683a281f8904b7819dc4574818f003cc02f4003a20166e05dc0196e057c01e4803b10202b04d781a2803a162aa803a1415c785d001c2783b101d0a048c01e8405b00195003b102454045a818e404d601a4003a042b9803c00
  | 30 => 0x1ff803f4826e2046e01b2005dd8173e84ec026ca040381d40057c0239a03df4219783ef41e0807200173a03f002426044941ce185be02148046e020d004a4c1ccb05288177844a00399603f601734052801c0e04a40276003f001d01059601bd80438024180502817df066b01ff803dd022740429c256805268195003dca26ac04a28172b066601be403ec8288003dc222ba05a001a7c04d58271a03dbc1726856402454049a01ede03db61d880777017bb041642e8003db01bc6056e01afd03dac217085e801cea8523818f003f402b5003fc01c2005912213904c8821c003d9e1af605e001d88042642b5c03d981719062a01ed804338201003d9223f705f10171604660270c04da01714854601fa4040d82f8803d861c0005550171184c8029d604c20187806540205203d7c1ff803d7a210c06270170d03d762aa803d7420bb060301dca03d701eba052d41ae1058c41a5803e802e680430817e805b801add8546022bd840b01e45051d81ba2040202f4003e58170286aa41f2c03f001eae04620217b851c817a0042f02b4a84c501c20051c01ad3046e024d803f841e0f069001b000498c23c403d4416f9851b02a6a83d40244203e7c1acc07440185d04600265203d381b90058761ac883d34231004f6820b20558017a003d2e3138045f016f0856a01e7804c801e96042c021b005ca01c8483d22285c03d2016ec070801abe03d1c249003d1a25f8057f01a340406023a804bf016e785bb21d9b8502824b403d0e1ab70516818b104c4b30c0040b0176a05400237003d042058049801ef086a08179a041bc239a03e281f8005b701c9803cf823fa0492c1b9005d0017bb03cf2348e0403818f60580e1e8404920201003f001c90851381b6c04a4026918483016d5861801e0603ce0241203cde227405a5016d283ea42a3005730189c054601c4d03f9027c303cd221e805118177604fe0237e03de017a0071c0224703cc81e6603e401a97868a01cb003dc02d2503cc01c56053401e06045701e60048e41de206048180603cb631e003e581827050f01d6d04ec020e8046ce1d0a054001b5103e0425f803ca81a04074401a898417c20d0046e0242d05c8016bc03de0266404bf016ba850d0209403c9828800414c1a828578c16b7853402b9803e5817c4050c0222004218276003c8a1ec3060f0174003c862354045301b3f05772211ec40201fa404ce01f2c0571016ae83d74324603f301734066001b5104b141e3c03c721d4e05ac0237003e80234603c6c1ab8060c01c548468820c103c661fbf050881734044e82f4004f5016a405d3c1a6a03c5c25c8045001c4d0550016a10486c2df003c5419e005070233d03c501f8003de01c0e079e0169c845c025bc040f81b240532020d003c4420ad84ad61e03852b018ae044e02a5403fd8185d059601d8804848228003c361a58857c01cb003f702a81048001692069001a5503d48201003c2a2b9805b68168f03d2c231c04830173405bc020bb03c202a8a041a01a4e054001a6284cc8259e03c181689056d61f9504a6020e803c121e0fc6660168603c0e2c1403f481c7a052801e0f04280207c052801b9005910168183c02
  | 31 => 0x1fffc5800180003ffe3bb8045d81950057c01fa4050701ffe049201bfc862b81ccb03ff22e80044e81c0e066601bf903fec242883fea24090690017f7045c0276004cb01c0e06180246c040f827f603fde1cd2055281a28057c02b6b0412817f105be0241803fd42490045d21ef087cb017ee03fce253e048f01e6005510206704218229504f3223700550817e984330359403fc0189c06dfe1be4052b01fe0045901de2054f820e80414029900429018c0066001ee104da0276003fae22c105c0418c9041502df004c6817df054e01bd984578299704ec01f6085730195004c5c2760043081b48060b02814040c01fce0414c1e0d07c00186003f922cdd840f81c9e0654020bb03f8c1fc804c441fa406388187804c802ca0040b01a04054b01fe004c38294003f7e1d88054a8200883f7a27ba04f8017cd074161ce0041501fbc040742b980549818e40445c2cca0510017c8860c01dbc83f68261c03f661bbd85e101d10057302d0903f6017c405480214e049ec250503f5a1db506c001a7f041802a70048301c8305b821eb2842b820f4057001bb305c4017bc8431436f2440501d88054601baf84ec01fa403f4223b8068d01c7a03f3e276003f3c17b686e4023fa03f3824900450021390544817b38484028ee04e7817b205dc01ddc040303018047401ef005970184204e7827fd8483017ad8543025a704ad01f92040201f9c06db0185d04164277e0414020b2060401e3004048276004bb41e93854181b0c03f0e2c4c03f0c17a4863f01d8f856a01f86048d81c93058c01c5f03f8133e603f0019ce06b401cb6041d01f8004b00276005e88179d040202760052b01b00056a020b203ef0292203ffc1b8906900179884b842b9803ee8181e05ae628b0042a81f7403ee21f0206ae0196e05320290403edc1c4d057001d7903ed8240004b6c1b7e85acc1bd8043b43168047d0178e057c01b7b04dfc249003eca231185b801c4403ec627d003ec4186f087001f4103ec01f6203ebe246c056101c8003eba2aa8055c8189c053a01b70847b0273c0447020b205a98180c04b3c2a0003ff0195905390235504048266d04b001cfc06450177d83ea22958046e020580621c1b66048001f5004dbe1d5b061f817790406c2ffd03fa817778582028b004b18215403fc01b5f05cd01c29047802a3003e88180c06e401b5b84360270003e8226d90535818ba0423c2680055e0199805a4a1d4c03e78295803fc01f480546c176b84ec02e040442817fa05f4023700440c1f38043441d44871581b6303e66280803e641c17053301ec30475021d204e001d7a05850187804410384003e5817e805d961b4684ad01f2c04a401e36859b020b203ffc2775040201cb0063c01d3583f481f26041a020bb07500192f03e4229ac04ab81830055801f2c03f482a30041f41ffe052f81755060a2245003e34189c05e74245403e3023a0043e01c8c0639017d903e2a2ffd047101d64052e01c2303e24220804a94237006400174c03e1e2dc6042f0174a85ec01d1f0565821ab040e01c4d052c8201003e12283403e1019bc06bdc1f41046f01f0803e0a22fb0550018ae03e062f25c4e001741863c0
  | 32 => 0x2ff40528018c005f5e1ddc0500027a8041fa1ef005ef018bd056a03058041f419e005d602682041f0227404b601cd907a081d88043802c88041e82208057e01cd5842f023b984f14237006f0018b4046fc2e44044d018b285f2a24bd04f08218d045601f8005a901eb284ec03348845c018ae069601ccb041cc25b0047d0251705f1018ab042cc28b0063c01a0405b0020be041c0315c041be20ec05a0019500519e2922041b81a940708023b9848bc20dc042f01fd9070801c2c04a402997041ac1e4985e8021c004c9820d604ecc1cb985edc1980043143d08042a8196205fa0227404ec0249004b001ec305af01f38042a02648041941ef0071f41fc9846a820ca0429c227406c001894845102c8f85a1818930576020d0043c02b500434420df06678191a05a002a000417c1afb85a4024ea041782b6b0468c1d88068d0188b847702a6204ad01f1405e8e1d880416c20b8053882760057381aca041663480044e81885863c0203d04e7820b2043bc1d8806f8421c00415a2c4c04308188106c801d9d04ab0236b844402b98057181a6a0427c2bc004e601911060e01e9d84530273c055801c8f857081879854a8305e841401bfc05be0239a0413c2568042901e96083a019f2041362958041341d5b056f0245404ad024de051001d7a0594019c804a8031380463819500648c1f2c05730255004122201d856d81d5204240293c04a701a55072c01e8704498208e041162a15060901867841122a2404e181aa606c801ddc0410c2cdd8410a1e7f85a001d8804e0c287804bf018ff0602129eb04a5021c0042001c7006810185e840fa3840040f81d4005ac01c6c846002298061801f7c05dd8185a046e02d9c040ec1bd805a001fe004de82664042cc1c65865882010044c42ad2040e01aca0771c207c040dc2070045e4262505e80190204a20290e84dd0184f8567021c9042602d000423c227406388184c85100288c04e00184b05660220b042182418047b225b407a101848040be25ca041e81d2506b40203a040b8237004dac1d49056481e8f440b238ac0430819bc056401c4d0630021c0040aa1e5285ff01e2704a602b50040a4183d867802370041d0230a04ec021f605910183a843802c4c04d881bb4066601c42841e02a30040921f4d8628018360502a2cca049801a70056102a30040882046041a01c3b87020195004b422bd404b001f80056001c3804458283804d641e3c055f818f0042cc3330049b018b7069001f3e04d58203a0406e230005a001f02046502bcc840681827076801e6f041d0217804062266405d081e600405e259204fec182285ff01fa404fa02b98042001d8805dc0181f85028307004158181e0618021cc0415022c8049802311866f0196e0404628b38404422e0055b01fff84040202205e801c1c071701816841f43084044101815055a020280519026640403221e8055981e600496026790402c18c00747e1e168460828800402621b705c50180d84022313805ad818f6055801eae0401c268804164227405ca019ec051d82568041a0189c06c00276a8452022bc043801c07066901b780460e2814041e81fa405f001dc704930200405028
  | 33 => 0x23fb84a5824de052fe1f7205aa82010043fa367e04500197d062361dbc8603024c0043f220f006c002010043ee3480043ec1978874402139043e821f60540027600621c1975843e22cca055501f3805a801eae046502c5504a102274067801ad6055802798044e8196f864a02e80043d02520047dc1dab07620196c850c02e15843c81f9b05a601da784ec028140515421bc066601d88043be325e04d70196685a5022ce051482649043b621e805cd01e7b04d002e23043b01962097201e84047b821d8043aa262505e801d04043a62f47051301bb405dc0215884d5028a4047401d96064501ae50512430c0050101a1605c8024df8439425d1c4ed222e006c3019560438e2b500438c2760068341fab844e823100510c1ec3067001951849b03bc40457819f20612021cc053cc21c00468021c006798215404d202760045c019d706c00239a044c82a0c0453c23700624019488436a2a30065401947066601f2c048a02be0045002a15059d81944050dc2aa8045181a0d066c025f804358269a049801ea0075001ce0046f02b98043501e4e059c01e5a051002a3005b8c1f8d859b819c80474c372004488193986132217c8585023a004ce01fc6059a81e450433a2db4043381cd40720023700433422e004440294b07cb019320459c2736055501930861e02418043282be0043261d6185f101b2705c402c4c043201c0e066602346044e8267004434216606f681a100484c2caa85400204605be0228304310218a0507c2194060e419248438d3b10043081a4c06e001d538534024558470421ef05958245404920271a04830191e878001f6805000217e0444c233105cd01d88042f238ac054601b12059401d49044e0283804c801f6086a08191705418270c042e41cb00604027de04bf02544042de1ffe07b0019c8043e42d00044101fa40609624c0042d4216c057c02064859181a9404dee3719042cc199805be01f51856a02ac0042c61d37864341e0f045c02ca604c501908072c01d34048d8277504b002b98058f81905042b626f0052d4190386e80239a044682814048ea1f02058e81e60050042ee0043b01a5e063c0230704c30215404494242d073c818fc0429e2ec2047f422e0058d01f3b04298241b05b801d228690018f7842923450048a81c8c062c01d1f04fe023700428a1f3386580207c042862eec0428418f186e7027d8044e821420427e2568064c0198005e80299a052b0199805b201d14842743330043a42036058981b36054602a1c04d7c18e885ffa29220438021360456021400750019d7042622ffd047881de2065401e300425c232805280221a06ae01c74042562e98042541ad305870202685ef02664048601d03058681dd9043802fd0047701a5e07ff81cff84244244804bc0282f05858196e044802b3404f801d0e8585021a204c80296a0462c1ea006db0199b04f742ade042301986058402ba40475023e08422a2085069f018cf04ec02958042241dc7071702205c42202a000521a1cee0582818ca8421a36d804b901b12058201cea85460210c0473424d005f781fa4043fc268e04bf01950080401ef78420824cc0420626c7c5ac01e6004354
  | 34 => 0x2ff406ee81cc804ec028da054001cf386ac020d0045f82db4045f6228c860001e00053f42d4a045f01a3a0771c262504ff0250804c5020c886ff01b6c0486c3330045e41f7705fa025e6048402640062dc207c064f41a32845da34bc049981df405fa01f950666026e80473421d8872001f6e046e028be049f81a2c879442a30045c825bc0474c276005d081a2984fc03398053b81ab8065a01e84045bc345004b242274067701a25056a028b004fb01c8c0622028b0045b025c8045ae2648076201af1049d42b9804c081f5c073601e79845a422d405d002254864301fe0046e03b8e046b01ab805cd022ce05fa022ce047401f5d0648c21f604bf03450045901b1206f601e6f04948283804f8028de862701c7a04cf22894053701f800672022dd0458029c40457e1e68076741a0e853643552045781ba205ca02a000489022bc047f4250e07df01a0a04f60288604ad01f4105c90208c846782d00065401e5d860001a9404562381c052801c0e0643e1fd40561025f804734254405ef020e8045562ffd045541b6c08940219a84ba822aa0465c246c069381e648454a2b5c0532819fb060c024c0054602d3f04542227a8618019f8055fa2e600474019f686db0270604ec0229e04f201f4806ed01b870453232dc04650288005c401ffe0452c256805304206e872901a940478032dc04b7819ed861e02760052f8257a04a7c1e3e05c2820b2054d52fd0048301ab807bc01e3a845142790045122dc605e8019e604b602bb9062d019e485ee0210fc46e02d0004506229006c101cd5852d42fe80492019e006ce02442044fc26fe844fa2058079802028046002840048a8202686834216c04ed024b4052bc20fa05be819d884ec041208474019d705be01e25852b022740564024ea06630207c04a5a2ba4044dc1d88075002049044d8292204620242d069001b00046002c900594019ce069a0256804b182958044ca21c005bb819cb05e802cd8047401bcf05bb02e23044c02760044be1f02083a01b30045f42b02050281ef006e401e1084678253f85274264405b981a5e044ae303c044ac1e600790022dd05c0823dc044a61f8005b882370044a2319684ae819bc06de01e06054e02250048b426ac0632019b9045ac3480052501a4c05b70213d8449032dc052801f0205b681aa005d842e68046081e0f0630624030448423a004ec0225d87e001c0e0459c2b5e046201ed505b5024cc0489024000550220590708019ab84e4035c4044701b1205b401f2c055802aa80459023280627020e80446627ec0516019a5876d421b704770223204e602ab6060401ba50445a300c0520819a1070801de6844542d9004452211e867981d4c058982a000444c199c85b102a30055802505044461fbf071581999845543790044401eba0654020a60443c237005dc0216605af81995047e0344104ec01ef0067b0210f051d8221a046801dd5070f01fc98442a2aa8045601e8406d202311844242a3004530289b05ad8198c0510027c2059701ab806aa41fef044182f400468c1dca85dd0198785b8c3457c52801a7005ac0270c0440c22080440a249007cc8198304a4027b4047101e9f067c0
  | 35 => 0x33fcc52502274060002178047fc2568062d0281406db01b9c04ea23288049081afb86dc022e005a002d00047ee1f7906b282520049d43138049201af707cec207c05a0023f4047e22dc605fd81af4047de349c05d301c9505fd026f7049682b2c055801f6e86bc41bf3056342e8004a402178068a025bc047cc26ec8510021a988af01aeb04ba029e4047c423700705429ac047c023e20561c1f6405fa81ae6855403f4804e481b7e0636021e1056102d00047b224d006798216c049202df0051f01ae0872c0219a852b026d9047a62b5005f881b8704e302f4005af01b6c07a801f5604ad02f400479a2328062702412058e22d52848d81ad78630029c7051d0252004d1c211608af01ad48478a33900478820340654020d00478428698624029d605f581ad00477e348e04a101ea806db02184055c823be04e0021390770021c0047723260047701b900798023c4049202718048842841069f01f2c0534629ac05fe81ac585f30233104ef836d80475e1f3a05f281ac285c882ca6051901bfc06716295804d9425f80475227b8072301abe0474e320a0474c21d207800216d8489023a6058981f2f866fc1e90050283b88051601d2e05f002028061e0269e8473a22ce0618020100473631e004db81ccb0845b250e04730239a05640256805ee81ab08472a36d8055681e84066602067047242ac004830231187cb81aac05d602ba4048301c2005ed032dc04718279c049801f1a871d01d1c055802e0404710222c06b401f1704c9028b005544214f870801aa3047063663054601b3f0612023ee05828266404b3c27600695021c0046fa2c6a049081b900828020d0048d8267785400296a05e981e6c048402c4c055201b990667a2140851103051046e6217f063001b5405a003b8e046e01b4805e80253e052b02370051002139088801a91046d62958046d4261305e7025c8046d0292205b86207c06c001f02046ca3570046c81a8b074402370054f0236404830233905e581fda057802cca04a881cf80798022b0048882880049e026918662c1a83846b232dc06c001b12061601eed047e02fd0046aa2a3005e381a7f054cc2d4804d341a7d879922a15047b825200469e1ee6075381e48051002ffd04ad02274063601ee285460234c054b42235869e01ce60468e39c00468c1a74865802283058e02922050a01edb866c0229a446822fd0046801e3c07a7c214e0467c24c00467a2c4c06b801b6c04aac2df0054901b0005df0296a050f02a5404dee1ed1065c41a68864c02c10047b81a6705de027de0487033300483022b3070b01a640465e2bc0054001fad0708020fd04cc8232e05b382338063901a5f848003d65048301a5e06b4021a205730232804a1023af065902448046462904046441d2987bc022f9851f028860463e2760065101ae50463a32a0057301ef0065761eb8846342a30055802207060301c620543c2c6f051001e1805d90278d04628246c046261f26c96001b0004b943528048a820b206100231c0472826028574820df05d781a49057c03720046141a4786542245405970296a047401ea70604022980460a3138056a01a43074401ea384604249004602
  | 36 => 0x25f684df82f400540026e2065401d6d04ca43246065a01bbd062a0205c850b82c7004d402c5206db01bba05bca2df004b001bb8879802e68049e82811049e62055880a02065849e230ba049e022e00750021a2057e026d005dc024ea062781ddc04bcc43d0049d41e3c0627023c885898264005460204b06aa4213904f842e2c0561021c007620204784d1027fd84b002ca6078001ba804ba032ea05ca01ba686e9a279c04ad03018049b62139067c01ba38708033f304f681ba2062402958049ac2a3004ac4228a87ff81e2a04e0c2afc054302625064c0276004b6029040585c24dc06b401b9a84ad0378c049981b9908880223505850262804bb4273c0621825f804d802e9104ae81b9487a1025530541024c60546026a3076201bda44c0038c705b201cd406200202804f3036d8054002274061f81b8d0582c2ae00497421c006a222d0c0502827b40496e2140087001b888496a352c85280210c061e028b0049642640064bc242d06a081b84053e0338404a881c4d06ae0226505b102db4049562476861c82103049db3450055801e0608340201304bf025f804a942fd006ca81c0e049462e63863c01b7987800247684da02dc60493e2116069d4222005c4032a0049381b75061a02679053b028c804b24237b075301fa4056a031000492c20f1069ba224e84a982496068a02140062c4201004a44432f049202010067801ffe05cd024900491a22470888020e804aac2aa804ec01c2007bc028b004a88279c0490e2dc6066001b64853803138057a81d8806e801ff38490432a004fb024ed861581b6005ad82f94058e01b5e869002922048f827f004ce027600843c1b5b84a402f3a048f020d607200227404f982a81057842230861382100048e6333004aa01cd406c2027de06e40247204c201fe20612821f784d3439e404b781b510804020d0049f02760053402a8106fb81b4e048ce2a7e05760225006110246304b40330c04e6c1fd786f001be405b68309e04f681b480691e2ec204a9825f8048ba24ea07ce01c0e05320333004ad020bb060f0233d04bf029a0058aa1fcd076201bd8054603a20053101ce6060e01fc9857302761848a22958060d8269a04b3c2a620489c1b3a8924023dc04898267004cec2625069c01f2004e34354805a181c0e063c01fbf0549c2b9804b002544068d01b3305a00372004c681b31865402cd3049d8274e05ac01fb8074101b2e8487a2d5a04e18273c06cb61fb484cc827a8056f4258a06e801bc00486e37740486c1f80063c026e805f10243604a4020bb06db022ce052c02fbe049801bc6087a0229e0485c2ee00485a28c8060781bd8048562a38067b01b1f879922625049682b74049802434064001c98056c43121848481e9f06e40288604de02424049d42613481601efc0483e2ca0050c421468605021de057802aa8056ac1f98862d01b138483245c004c801b120684e20d00599c241805d8421d686300207c0534031c4049981ef007380238f84a3826640481e2958077701d880481a2d1e056881b0906020241804814319684bf022ef873801c4406c002c4c0480c1b0486ae0289b048082940049202274073501d1f04802
  | 37 => 0x27fb079b01d1c0589e2c5a04da0236b86dca2c4c04bf82b8005b2c213c865481c7b84bf2421e056d01c7a07800224a066f0276004bea28c80750023dc04be62c4c04be41f1409340256804be02cca04bde27de0652822b004bda2f76063901e2a0708022c805a002d90051b424c0865181d7005afc3cc904bcc1d01069002c8084fd8273c05c4023cb083a01c69856a0329a04bc02718069c0224a04bbc2a3005ae4238207e001f0204bb63b1004bb41c6386d622a24061a025da04bae227406e4024ea05680336a84cc81dac0792022200518c2b5004fb03118871701c5c0517c2c2206ae01c5a864d024ea04dc833f30528025d8064c81e0f05da83640051a81de207d2027b404cc8295804d04236b878f0206404b8631380516021ff06ae025da05e8025c205dba2108073c81c4e84c05438004b781e8406780241805a902b6b05a00273c067b021f604b6e2c0604d58211089d80258004c9025b604b66291c873001c4584ec03663060301ede06720295804c802d4804b5a235506ce01c41070802bf8052381d40064702bf505128330c04d7c21e807cf81d8804b4a340805610237006cc620ef84b442ae405a542ba8064581c38057c0399604b3c1c368759024ea05a48259e0510c20e8878002be004b3230ae04f381c320786022f2055f028c084c802ec2070381c2f04b26325005a301cd406c92250984b202d24059402760076201c2a85d3e34bc04ce020340672028ba84b14258c051f02463897201e5a04b0e2bce04b0c2412069a02907c4b082cca05e8020d3867501c2185cc03de104c501d2e071c020d0062702af004f742328063f823dc04d803441055b01ccb0780027f604af0276004aee2d4806c441ce004c0032a0065b81c1707e0020c584ee832a004d9424ea063d820fa059dc2bb204adc217806c2a2a3006030270004ad620be877d01cb304bf03ef8051a822e006ba020bb04cc82568066c0231186ef01dbe04ac63b1004ac42010063b029ac05cd028860505e20b40720021a5055802ec204d401c9e08e98256805080255c04ab22b98063981f2c0556031a1059a01d8806840230284d58381c04bcc22b3076381ccb059943138055501bfc0638028b004bf028728517e2d0007f801bf904c0c2db804f08237007f80242584a90254a061e023380636821c004a8a3db304a881bf306360227406a902b2c04a82255a87498218a04a7e31e004dd01bee87e0022ec05148297c056d62721063481e1b05460303205ca01fec070bc239a04a6c2e8004c5022e4871801c7a060783124c4b781be586c60352804ba0276004a5e208a088201ce00550032dc04a5824b406320217804bf02e5005c462625069301bde04da0342c069001cb906b5a22d585928252604a46262f86308216f04a423b8804b78207c08880207c04cc0252004a3a2db406b4021c0052162b5005cd01bd386ac023f7054d0307204e9c2178062e81e6005904357004c201bcf076c02a7e04a242514054c0248b88b801c7a04a1e333004b902640062d022bf04fd826ac058ec237007f5c1d4c04b703a2004a101bc606540251405e802cd4850d02490062b82283054a02b3404a041bc188094
  | 38 => 0x37f2050101de2089402a0004dfc2a4684dfa2bf2067f81f02059202d80065101fec073a027f604f503a2004dee221906a901d3885d8434f086588202b0732028ef04f0026f404de22c4c087481d340508031e005208230d0818025f804dd82cca060a2242d06bd02160054f03d0804dd01e840706e24c006ae026e804dca26ac067b8266404fc038e0052681e0f07c8026b2053c82880058e02a6207f801d2684ee430a2061e0232806d60220084db4399604db2296a076801dca060782d5604f381d208729d32a004ed026d605be021f9883a01eb405e803b100504022f206ae021f604d9c3180061082760070201d1904d963678058b01d1786770285306b282a0c04d8e26d406f90242585100308404ec01d130a1a6262f84d8426c404d822fd006db0241804ec0355205d001dd0070e025da058902e8c04ec021e486fec1e600691c3a2004f68222c0674028b004d6c2b2005dc0244c87bf01d0704d6631000547827f00750026250502826b2062b821da07e001d0284d5a46d7053581e960672027be8603026ac04d52257a872b022ce060c0303c04f201f4107bc0243d84ea0302404e602b5006cc021c004d42339806e701cf8078dc21cc051d82e6804ee4297c070801cf505fa0334884d341dc7075c032dc04d302814050a024ea08610237004d2a304804d28249006ae021c1863c029d1865402605866d81cec051403f0004d1c1d8807bc0242705c882f400582021ba866c822b304e34364f84d10210c07fe021b70553428c8057482f7607f901ce304d062f4005c701ce1866b02fe805070340804cfe245e066a81d88069c0302a057301cdd079e029f584cf42d6c04cf2254c085e01da604ec030b305be025f80669025f804ce828ec060002990073541f1704ce23e04053e81cd40754021a205f6c29aa84e0024090690027a805898313804e301ccf89240253c85978281404cce285c066681ccc853d041a005c281dd00666023af04eb82ff4059822633073c821c005c1c2cca052b022e0066502b3e04ec0299704e0c21908a2001cc384f7431a604e182568071c02664050c8265806048276006a001cbf057a03aa7050101e7b06e4025c685bf82be0053a0218606eb4241204c9a3390057901cb907aa0258784c942f25c5124357e469001d8804c8e2f4005be01d4907ec0258005a902dfc050a022740660820d005bd43a4584c801cb0068a02c4c05770295804c7a23dc091501cad05216333004c74249006f60250e051002970073802266065e81ca884f0039a804c6824000732c216d85bb0263404c62295807d00273c04d7c31c4053581db507a40290404c58262e04c56281d077701c9f85740373805b981c9e06c00234604c4c3a8004dd023c586a801ed8068a02c84057301d64072622e2304d58262204efc295807a101f380578033cc04d58225007440215884c34261c05e80273c078a8216604c2e3bb8055801c908682023b6868a02ca604d4c246c06810224704c223b10052081c8c0843c214e04c1c2880063c02ae4068801c8904c16302a865b823700657024df84c1032a004c0e2290082001c84861082f9404c081d6406d602df0057302be004c02
  | 39 => 0x2ffe85000280204ffe23000b0501f1d05190320a0574825f806aa02b50051282c8805ff426c007080205205f003f00052081eb10737a257885fe82dc00510c22f587110253c85f133996060001df40870024ea04fdc27f004fda34080767020b2051003288062d01fbf07cb026b084fd0341a0528022eb07440223806a903570055f81deb0734629eb05b302958054842ca607fb01e96050dc3bc604fbc26e206a50256204fb82a300798022e08732c1e2f45340439204fb02400072a022dd05fa02f8804faa255a8798023dc04fa62e7c059101ddd88e80311885cd02940050dc29d606a281f3805e803615063f01e8406a202610055c0372004f92292c078401fa405f7c2e6e05af01dd4873e02cd304f88313804f8627d0087001dd184f8235ca05160296a0924022c804f7c27c0067082544069f8221404f763cc9058bc1dcb869f028b00703827ba04f6e29580771c25f8052443e5804f681dc7083c022bd84f642b0985ac02f40072301dc4056a02e52065402208077a42535053982fac052e022b6879002370063003a20050a01dbe06c6032dc051002a3004f4a26ac099901e5a0620031380507023af069b0277084f40341a05f1c25e6069a81db6853f4405605a901db50758023d906254294005be02c1406db023a604f2e321f055501db089180278d052b02b5004f2629970725c21f005100342c05ef8227406ca0239a06300374d04f1a251706ff01e6005eec34f0051c01ec307bb4345005158278a05dc02297087001e4804f0a35b384f082b2c0732025530502827840621627ec087001da00505c377404efc205806e402ca6066602acf0589823e006948252005a40331a057481d9a0891c22890502831e004eea2e51869381d97053203b1006c601ef006c0026e2050682f64054fc2886071f41d9286780330904ed81d9107c20296d053882db404ed22989082c8252004ece2f1d0525023790777024f185d802766061f822f3c7e001f5304ec24d64052f81d8806900227406270276005a00286e071c028b004eb6309004eb421c008700262504eb02bd4055e02c4c07ae81d80854c4313805e681d7f071a62760050b8345004ea22a15068d81e960750036be04e9c1d7a86ea02c4c05a002d0004e96237008ca01e0f04e9232dc066f0235e068c0259204e8c2a9485e442a30068b8206704e8639a404fb01fbf09240275885e3829c404fe0225806c102a1504e7a38b80502820bb08880225485f00273c050702dc6077701d6a0531c348006b881d688689027c904e68333005d0023af068881e0005e143b1004e60219c074402c4c0547027300510026ac090001e4805580319684e54248286ba02b9804e502a54063602243078a8201005b4a3b10051181e2a06860223f85df032a00594026f187200233a04e3e2daa0597021c008dae24ae04e38288004e363720068481d5385074371905dd81d5207740223504e2c32a005b20262508458218405dcc2d9c04f681deb06ae0300cc59502e9e04e1e222e084001f9504e1a3c1e04e182328070d6241805a00270c06b4025d7868181ddc058983e5804e0c2178068102814068a0270604e06222388130231f05230
  | 40 => 0x29f586d5824ea053203996054c023280834027f6051f82c4c051f62b1108fb02097059703a20065b81eba06d402a1505368357905844266887170218a070802fcc051e41f8007e2430ba051e02ee0056402808090001eb285580396c06120262506d2023ce851d428ec06540345007ff81f9e053e0396c051cc217c87cc02659865402c5505a6623c786d082f40051c23692056a01ea809b0023c4060e02cb8051ba2e0e073001ea50580c3bb8065401ea386cf027990592835280618023bd07c501ea08658837c8051a8230406ce032dc051a42eec051a2283c896001fb00567c2fa2057f024bd081302bd405198297f061ec256806cc81f53062c046d705190246c06cc025e60666030180518a263b878f024b4053ac31e0066001e9188dc028d7054402f3a055203138073501e8e8517a3840065101e8d086e026790546032dc05172277a06c9822ec06ae0350c055c8206106c902de1064a02ac0052e0239d88d602154052b03f00053b824a206f6024c0052f82ffd07c3e286e076801fa40534039180528022e0079f2276a8666028aa0579c280107c0024990514a3a76451481f1408ac028b0052b028a405d0035d3875681e7805ce02f6a061801f6507080281405610438005136238887818201c06174348e05cd01e720754e2aa8058982898052802d16886a8237005126335d851242640084002c4c0557828920615c24ea0785022c8057643d2c051181f0208040237a86f602bf385112274b86c1826640510e3d400510c237008cc425ff85108288605ca02dc6070001e61852443c61c762022bc06c00246c050fc30a80555025f808af01f320648233d805b2020bb06bf03738050f02be0050ee2369081901e588654032a00520826ac0834024c0050e432a00646827de06e80211e05200421e05c701ef006bd0290406108286e050d62878087142463055a43450051f01e4e09480235b05b702d00050ca32a006e70236705a002f24064441e49874b22ca605c50352805820235406cf41e46860e43ffc050b81e4506e402a69052182c28063c0271d099901fa4055002f16051d82b9806b90278d058082e50060cc261707b001e3d850a240f8050a020100747e2ca0060c02aa80528025cb078f8244805df63480050941e3789270270d852b02e200555c2a54079e0213d8524432640780020fa06b60233b85084348f052d42fd006b581e30068583234057d81e2e889802f3a05078283e052802530080d0228005072421e0520825f806b402331061e029a0065402760074301f02057c041a0056a01e2587120279f063c82d6005be0245e06b282a15051d0324605178256808b8c242d050542a30053342edd087001fc2051dc32d5060601ef007e002b20050483222050462664077101e1986e403594050401e1806e402df005a0031f8057902814083e81e1505036313805d84241b073e226df056682be00638a282406ae81f200502a4650056581e0f07a4024c0069302b5005184277f878a829580501e2ec20501c1e0a88040292205fa02e9e05be02cca06ac81ef3051403c10060181e06088202418052c0301805b80289b06ab81e030661832a785004281406ab0
  | 41 => 0x3ff80540021f60795e2eec053fc2a00063c02760086702262053f636b0053f42b50083402b98053f029fa064bc25e609c0020e8053ea3f48055e01f7706fe02df0068242d79855142dc6076b0281405fe030f2053dc1f7289924275105b80316e05b802ec2075001f6f855f03b0887320215406fc02610058483d08055142d00079101f6b0648c30e4055f8201007fc0329a05b682ea40607826640861023e8053ba3840056b825b0078f6280805fb029dc067e62c14073301f62056804cc8053ac1f6087cb0273a864682b5006ae025a7087a025a7055003720053a02760085e02496058982ffd0539a310b07f8021cc0539630c806db0210c078c22e80053903600054fc248f06f68222d87e003ffc053881f5306f602be3053842fd00538229d609e701f5005fa034d4063002595076202724057302d3f0642c2adc86f48222c055a4416405e801ffe08e80268e0642029b80549029a9079802d0c055cc34c98536421b7085802c4c05f5029b20535e303c078742010057d03c0006a501f41077e02476854a83840068402aa006f181f3e0676a309e0534c23b807ec033ae0534832a00534624ef4a0501f39853423d4485478257a06f0029ac062702b08063e4270607cc81f35065403d080594c20a0073002c52063d837c2054602465072002571054c4340805f1020580a0e026a3053242994059943b10072301f2c0531e362406e70220807ec026f70546031ec05316273d07ff82580063b435c405aa81f26074e02ba405ef02d048560426ef890601f23054cc3f0005460292f87b2029eb05300298207200256807150241805a90448e05478256806ea0244c86780297c057e428340895028ec05e8032dc052ec1f18889902c88057582ecb052e62b8f078c01f62c60a23e04063781f14077be2442052dc3960054002a8a06e78207c0636c38e0066601f0f8720032ad85cd0296a05e802974094201f0c852ca33cc052c8285c07e402437852c4315c06900292d0738025f8054603a14052bc1f068816426ca080d8295e05580253006e482706052b245060544820b208dc02ba4052ac295805e80309a877701fa4052a632880633023700786028ba8590838ac0529e2664087001f950632433ae0529822e90801631e0052942ca0056402805884301ef605e60344106030252906e102904054e82f4006f84241b8773c1fa40528247b8060301ef006e0024180666032a005490313807200252005fa03020052741f9b0a5c027f605460293a0526e2ced0769026d0058be37fc862e81fa407080240d86300357005262289b08700214e062dc3720055501f8006dd032a0053882ca305e202760088981fbf058b43548056b82c16076ee25bc0524c292806c002695887001edb05246457b052441ed986db02fa0062b82ec20549c2602076d426538620033720589820b208b8023f8859b83330053f42ff406d981f7a0535c2ff6070e02139083402a3005228315c0570c2920070c01ecd869793b2f852202034095a02b260521c2ac00521a281408e982580052163330052142880070802b3b05dd02db40627c24ea06d681ec48520a492005e801ec307686255307620290405dc0
  | 42 => 0x2bf5080402e9e055fe25a008700288005ca43de0057a8203d099c0259c855f42d780643238ac07298222c055ee3bb806a5024d8072902848855e8339c05dc0276008e30203586714389a0627021660798033d8058c03570055da29d608e682031065c032180570029d607c02299885da8312006c0029f90726820d0055ca46d706210202b07b602904066f02ae4058d4319c0809027f6057c0348005ad820268b4002b7a055b8315c0582c2d090750024c0055b2377606a50231607bce257d069e037b0055aa282a8723821de06a5241a005d7820bb0723032f1059702e44066002576094b0201a85ab43b10055982c28074e0257285a282e6386ee82a984859820e805e8e3eba05730201487ee032a006ae02c4c055862863072082a300654040bf057a82130088e02568056e030f00557a302a09990200d056a031e007a10200b87740296a0557039a805a002f400759023b98668435700556821f608d602cdf055642ab405d302a1509000256805e3a36080555c2b98071d02805061902eb006cd8268007e9020ac0555251600555020b207620266406ff02e3c8618027fd878002814056a0352806120249009a462fa0056682aa20553e2cca082001ff68553a3bc406648227407c202df005a483330056642b9807b181ff20783c34800552c22e007dd031f3855283504056a025418885021db05f00381c06a80265207f9e28320551c2a90066242db4074701fe9058e046ea858201fe788b80293b873482d000550e253707ff82be005cd03534055081fe30882025338613034800570035e5071582520054fe3b3a06bd0208507aca27d8054f836d806900252c87bc0207c065f43bd205a00246c071402ca0054ec2a78054ea31380b4001fd705620318c057c027de07130303c054e0315c07440252207a101fd2865403ffc057481fd1082002625069303600054d22b98071182958059dc383f062dc1fcc887c027c185c882a66054c6364007a7c218405b54388e065b81fc8081402c4c055f0374d05aba27ba070f82454065ac3598054b420bb08ac03168066802a5a0567c250d094b41fc0854aa430805b3829c4075002509856a02c700744029b687ff81fbc0549e3e8205d842a15070d027ab068a02f1c05640250288100276a854923d080549020580a2182a54058502a4805fa02fa3070b820d0069c0357f8657020df070b02d92455c03a80056a024f807ff8229806a0838f4060902166070a02f4005b002dc7854722efc0948020460546e31460546c260108e3d293105e802d9c06978285c076c02430054624c4a054601fa4075c024ea073e02b98063c0278d079e0288005456387005454207c087002b9805580324606060303c070681f9c8544a3840068a026400870024df8603032a00544229eb88c00207c06ae035520543c1f96870503c1e054382a1e05436272109240220b06040367e057f0273c07aa024d50573038b8069002776873801f8f05aac3b10066602311879922977868102ba4055bc2a1c0702825dd0541a3ffc0618020580a2c024ca854142cb805412310b07cb025f80540e35d006cf020a0072c02767861f836d80552c26d4072c01f8187980
  | 43 => 0x2ffd07f2825bc075b4335a0594020fe8755031920649031a10654029890960020fb85a0041e0057f027960843c28da0597031e0078c02b1107e7020f7057e64567c591025b0075302ec2073502e200594026720a0502ad205a1036f60591020f108ca03090057d42f9b857d233390780020ee07260333e0744022e908af029f045bb03cc0057c6279f0750821c00695445740645023ee075002e1a05a402e6805cf42f1c098582184057b63330067b028de885c02d0c057b0324606ace27d0074e82668857aa4bf005c582370083662760078602bd4057a22b30874d8277205fa03ffc059e820da8a2c0291305cd02d6c064203138083a023dc05ab438ac06918258c079002958059083b100578a290b8930022ce0690c3314059b82250086103dc205e482bc20577e29d608c1020ce865fa3b6a05778276007bc027c9059203720076742a62081b023b80576e3d5c0690021780749028fc86db0341a05e2c2f4007488275705762399605760218a0af80263a065402bb0059103624078f02574058c03bb806f6020bf874702e8006800367e0574e277c0888020bc86c4842cc0574820bb07f202ddb0589832bb063c02b6888bb0234605b2032ea0586832a00816028e6058982c550744026288850020b3864684b9005f2820b2077a02ba4068a02b980590428de883382958063a03c0c05724227408b802e8305720384005a3c2f780742820aa85f10367e08340215407dd6261a85714345005a0030700870023a60687c37190570c2331084c0310b057082d000570626138afd42730057023be20570029c407d202832063702f2686b882ec207770209d0582c46e0056f421c007da22dc6068582b7a073202609073e8292205b903cf0056e8261308b20270c062702f8805ac033ae08fd020940595c3624068402092873d02ea4063003ffc056d625fe87800208f87c003830058502178080c0323405bf833d805d8428b188af021c00580c36eb86900270f07e602b29058982b620681c2f7807d54227d0574f450605820238208760276006d2030eb856b22cce07cb02cb8056ae33c305e9820808a4882a30063102b56058ec2d87073882307058304cc806b88207c079e027b40569c3408063002b3e08070207907e00328805910252007620327f056902eec0568e276009f0025f80568a3b1005bb02853083a02c6b856842b4406b402b54880d82070062e044e805e5c206e87680288c06db0360005676295807cec26eb0567237f20672025680924025d10566c2ed885e503840075f0206705b8c3598067b0206589f402a930566039600565e25ca073282508067a43aa705d182142076203567070382d0005af029d6895e8205e0564e39c00564c27ac876c02c4c05cf8300c0768025bf87a10210f057c047700564027600888025bc06b0c2e980563a2a300838026d00594c36908563425f808a002ff4056302b1a05cdc2d480898021390678035e807110204f072e026f705624434c45b442e83072d820f40675c37200660020e80820034bc056182b0e056162b18095a021c005df041ef8561026be0834025a70560c2b0806ace285787c502ba405c463c600574820df07620
  | 44 => 0x4dec85a0021c0089402a7e072c0313805d002a30085703018059f637c8059f422fb095302b9807e0030c0059ee2f40077e823c1059ea40b006be822bc081e62afc059e43b1006cc02c4c077d821b406f603b8e059dc288008dc036d805b182cee065b8274e8b46021af859d23a2005b382ec207a802cf405b0030ac86bc4304087b0021ab06a403f00061f821a988e802ca606f683360059be274408c00286505b00448e06d2021a508fa02740859b42e68059b23d08081982442061e0345606ba02328088c02c8805b68416405b8c2739877882a30074283b10059a0219c0817e31e006ae02cd00599a2b9809d8021990654046ea85d902853077702b6985ad82cca07fe02ad20863c22410598a438006510266407760299706b7033cc061b02cd3088802a3005c8037200597c242d09b64300c05c0830f00597630bd87e9021dbc6640416407170218a080a02832061983de005b8029ec88130218707080342c06834238b07bc03e0405a9033300595e302009720218285ab437e60595828380a6402716860402e50071e82b4a8771828800594e44400594c249007da029dd87aa0303c05946289b080fc299885ac4477006600217808ee0270c05b20333006e40324607c80234605b8c391806b102713886102b3b05ff0359405bbc2a1c08800221107a103c8e85c58216f076e035d005de82c94059222f400ab90273c065e034020591c281d076d029c705918377406aec26fa881c02403059a94b14065d021660891c283206e402e6805d0035700798029c405fec39f80590421618ab002ce9859002c82067203234080942628058fa3cb406e70221a076a026ec865b041d0058f22b1c07698215a06f183b800666023280854a3219061082c76065a026e5895a0228005a943ffc058e03330076802ba405f0c2f4006aa429a909ac821f6058d63e58058d4214f88dc033c486a98317405a0026db0766827f906c00378c058c8245a0a0922df005bc032d0058c2359407658224a058be382a087002235079202c4c05f98354c058b62c68088182143870803ff005a302142090003051058ac3441058aa2992897e02604060c03640058a427e7080122bae867502ee0072d827de07628244805b2455140589825f80762026c286df42c4c069002e9f08c2827de0588e33ae05d4825f808dc02983859b82ffd063003330093002131859b03bc406f602208083402c4c0587c3738065402bf2075f82475079803cc905874212b875f033960587038400586e26b109990212885f443b10068a029a007c6026ad866f0313806ee83234075d821240585e44e80585c2208092402d5a06a082c2e0585626a6875c832a005c403e2e863c021c009b4026a3064f02c280599433c4888a0211b05a003b10069f0276007ce02be7862703996066de269c075a82298069e437320604825d4089ec2e59059c82d90059702dc60aa8021120582e41a00582c296a075903480058282c16069cc269188610224706e4046e005d60210c07840268e0723036d805cd0294f075782dc6058163368064b0210789d802aaf85810325e0580e381c0804021c005b003bcb869a822ce08e8027b40580434e005ed4
  | 45 => 0x2ffa06468396605bfe2fa207e00233d07548407406318232809600352805bf42dfc05bf22c9009fa8286205d3c381c05bec2cca090002de10691031d107212283587a88245405e30542a05f28259e094c0283206e402df0069002b11081f0295805bd63a1e8643829a0093003051060b82dea05d603330097f023a005bca3f4807200247e07e002df0064143fcf05d302da407a58226808b8038e005fd023280848a33ae05da839c00612c282089818262f85bb2408b06ae0294607a40281d05ec02dd807d04313809600225f05eec46e005ba4236708bc02d2886df831aa05dc0303c07a28316805cd0394e05b98243609f0c281286f602dcc063f03567083b0225605fa0460007170225487ce02cd305b883cc0068a0280b88c2827de071963dc205d48281407de03012063d8319685b7a2ae40a80023dc0628c356005dd8292b0911b3a2005cd02f4007200280107e9022488688052a585b6822470852027fd86db0345005c9430ba08af02922060403552070e02568092402c8805cf832dc05ca03720079c8223f85ca43b18083a0276009c4e27f305b4c3b1005b4a2d00079b8272406d8c3ffc05d00223988340371106c00308405b3e27ec0a3202236864ca41a0060182a8107d202b1105dd0316f887002c3307e0025560609c3ffc05b2c2718083ba2abe876202d9605b262a1c09900290705d84433ec5b2022ce09720313805c88337805b1a38f4083a022ce0682037c806d502227880202e8005b10457806ba027d7080d023100708038f40681022e008700319685f1031c805b0237e4091b023fa05afe399605afc2baa08ac02c4c068102d7e06d2c27cc88e30270005e00473405af022bc079402d5d08a0c32a0062ee2aa0879382c4c05ae63cd005cd022158af802cca05d282d72067e02fbe079282355061e4448e06d082ac007ec027be85ad43a8005c702c0489ed022ce06cfc396c06318220c87c003b1006030313505fa0290b091502209867c041fb061c82b080891c27b405abc35700709e2a8a078f8241206300483006c00276007bc02bf506cd82ed405be02d64083042cb805aaa38b805eb022f20bd0027a985aa4312185aa2393788e8026dc05a9e34e206cc021fa886602df006790366c05a962f4007bc021f786cb44b9005be022aa078c032dc061902d48075902a738a3b821f305a8634d4065402eb0078b02d5285a803b8e07038279808a0022f506540443405a7821ed088802d48076b03018062a62bd6078982a2406760393b05be02298090c02e6805a68384005bec33ae08610237005fc43b8e07c2022ce083a0278a05a5c3af505ba43219081f02310073ee372005f2824fc0958037c385c082d2a05a4e2783099002a0005d843f48063c028a407860289b067302d2406c542f40c8af021d80613c516005a3c21d6878502a4e0708030e706720295807bc0289b06270406c05a3029580aaa0290405c882d1805a2a32cd08cb824ea05c40390d87a10227407830333005a20362406540287808e9823a007bc03a2f05a18246c078202f5505a143a2005a122ff4097e021c605a0e381c06ae029f588cc42bd405ed82f40076202d100780822b305a02
  | 46 => 0x2ff408730241205dfe41f406d8c24d8099c02df0077d031b005fa02f0807d48305105df2421e05f2826760ac80291905dec2ef80614434e9087b02b080678636cc0870023f707d302e4406b503f4805dde291207d28242d0783f4ec005dd823310906c314d05dd42eec06f00307009630232e06ae03ffc06510313c880402bf985dc82ee60708c2b8f0a000266405dc24d6405f10269a083e02eec0708035a005dba2bf2088802a300708036b0064bc23dc0b3282d690610835a005dae362407ce8250805daa435a885b0231f07fe02c3705da43cc00663035280874824b40705c36a2060c0231a8921034bc06b3037c205d962a15095d02a30063243c8c05fe82b9808ac028ef075003288070442d8708280231305eec555006030231187f8035ca070382ec2073802a70087142a1505d7a3a7a05f1028140ae6028e485fa03408062703d0809900230a05d6e3686070202640086fa33c485d68381c05d662a1c08650230588040432f06a5028140810032dc05d5c3570061802db40aa2825bc05d563bb806ab02a0307c702d3a85d503294076f82eb40834022fc86e40465005d4822fb09a602a000750030f005d422e6287f30360005d3e44e80609022f689cc02e4a06ca8303c05e8030f90937823a005d3245c0078c022f207c4029d6068a03fc186a802fd007c3822ef07620365c05e682b5008a20375f060403084066de29d60ab00250505d1a3f3905d1829e80894031e005d143594073862d1b8867823d606e40414c05d0c22e4883a02f2b07a103cc905d0628b387c0829df060543fe00708022e00a87e2c76064302e8005cfa416407bf8238e05eec3ad486f9022db89c002d0c05f983d0805cee2aee089d027d8072c03a2006270288007be033ae06e003259869002dc609a0822d405cde3e200655829cd08e302b8905cd8315c082ec2bd507d2c232145cd25730060f027cc07bc0289b06f60301805cca2b818aaa02dc306c00362405cc4240009480359405cc0324605cbe30ba07f50295806a003de0072c022c508af62b11061a8402005e742ced0870022c207d743aa7069f0240907b90343505ca82fd005f4c33d2caf802370060c044e805dd829b208d40288605dd03390079802b6b07b7827b405dcc43d0063c025c6885c22cdd87f2032a006720287f07e902be005c8a492005c882568094202a00064f82e440708038c70893022b005c7e35fa072cc2a30085002f7605c783c5405c7629890960022ab86ef4416405c7022aa092403c0c05e382e3805ed42b5489d8022a706e003d3585e082ff407b302d8706a5034e006edc2a5408af022a285e80459c07380237007b202aa807350366305c52335807b182c4c05c4e3b1005c4c229c8c3002b4585c48300006900307b07b08286986ae043b786eb8229808280285c06970376805c3a2ec208a88281406eac3db005c34229387af0384f05c303840069602ad20ae90237005c2a39a805f402f8808526285185d702e14071e8323408c80253e05c1e466206810228a87f80317407a102e0e06480295808b582973076743b9405c10228609360298205c0c41d005c0a384007ab8228305c063a3007e602281884f2
  | 47 => 0x3fff07728274e080002a0005ffc4ec0061802ec20870024b407a583b1007cb023fb88aa237f2062702ffa0675c30040999023f886250492005fe82caf095a02ee185fe42ff40731433ae09108291c06e404344061e023f287fd02cf1083a036d805fd629ee895a02f40064f047b005fd023ee0ad2a29eb0610831680720035f708b80295805fc63e58072f02be007fb02fa0061003de005fbe2dc609e7023e6880ac3be20610823e507fa03cc905fb433df86f602e610a20024f606d603c7c064c82d0008de02cda861e03cc00762029d987f8823dd85fa256610762023dc083402b7a082c82fd005f9a384008a202b0805f9637c8061f826a30af8032dc0654035e20615c32340840028f8062443bc4075f023d30aaa029cb86f543b94063c02fd00843025f80729c45ac05f7c27be87f503b1005f782fbe06d202b110aaa025bc061743dc2068283138087002b50066d036d80766e2e680918023c705f664ad005f642517089d23624078f0338405f5e2c4c082002aed0774042cc05f5823c1098a029b686390381c066b43a2f889b82706062803b1008dc023bc882802cad85f483e28062ac341008ac02463072543f80061f8246c0a660352805f3c32a00645030de0aad828d405f363c4085f342adb07ef02e2306ea8318007ce029a5089842679064d4546005f28259e084c029a1872303b10070802ee187ed82c520667c3782060782ac00a5242f76067c82f8e0606c31f509b00249c05f12480547680254407ec0348006270391805f0a2c8f897e023a3087a037740666023a188d503be2060783b1c05efe299009810239e861743b6a07200352808ecc2aa8060402f7c071f4373807e9824ea064004d23069cc239889d802c80875902f760648c29858891c30f00603046e0060182394097e02cca06c7036d805eda357007e782454067804328075b424630960030510662838f406c60297b07e6826d007740405d863d828a407e6031cb064683330060002f210d06824420604039c005ebc2cca0816032dc05eb834bc07ab8313807e48288006c404a1c05eb02382088ce2a7e075903630067502ffd081f02a9c05ea63be586c30237d8ae602ea285ea033c00609c391809ed0237a860643b2e07620237909040296286c003db3060f0310b07e182ec207500372e05e8c23748889a3c6546c1030fc05e862b50097502371865d44fb0064202c4c089a02958065343138081c02c4c08880241205e76498005e742c7007df02dc60753836d8062a02951090002a8105e6a3f4806f90245a0a8c02f4005ff82f3406114381c07dd824480783c421e071402625080a02c3d05e5845c00690029468884c235f87bc03d0806bd0235e087a0352805fa0352c85e4a32a0096f0269a05e463704060182d0009c003417062702f22076382a9a09480286805e3a4db205fa0249007da0293888dc02f1c05e323222096002a6605e2e417605e2c2571096c02e6805e283774075c0334888250234d85e223e0407440285c087fe2b7a05e1c3e7006c482c1f098002349070ec3d4005e142347883403ff0067e82f0a05e0e2c680aa042344871c03f4805e082c4c080402cf4060783a80070d4
  | 48 => 0x38f1c620032c407a582ae00915024be8700054600654024bd08ce02adc882c83cf0061f22f78085b02e6806f60392606ff025680aa0431a10639030f6067203b10082882b08061e249d40757824b4095402ad206e403d08064a42fd00a21829f40756c39180636026ac08a603909073a03996061ce2ec209c9024ac861ca4650061c82c04093e02ac78654032880a2c035940898024a8063004aa60630029e8087002f76075483570061b62f898a1b02dc6063243f360678024a209c60348006a98366006600393788c7025f806fa038fc07530249d88d1235280635848240619e2ab60822828ba87bc0424507380249908e2033450619433300619236400b81024960703838ee0618c301809d802dbb86188385e0750c2b35c855029d0062d453ac06a682490092402d480900030c00617a2db4081f82d690634c4f6806f90248b89c002f3a0617030ba0718e3624095e825a106a503cf0074e82d48081e02ca0062b83f87062c433ae094802886078da3b800615c26b509d803f480615830ae061562a968ab00247f86f40447a864c82d9008ee02df00614c37b007c0831ec08c90247b0640c473406f30254408560305e87e00362406f0031e0081a82e680613a4164063c0261c0c3002a88862703b100627038ac0819829ac0612e3d7f079e02470881902d8e887003a5c068ac2a8189194246d874944ad0067b025b008180381c0611c34a2872c0313809b7027930648c3c28061143450099902f0b8611032340747c2a770a2fc24648610a5460062e827ba0894030900747030840663030e7892402f4006ee0389a06e70245e8a0d02f76062503c54060f636a208148245b86e4045c008520265208fc02a69063583a38060ea3408081382508082ec432f066a82455893c03d08060e030720621c2a620b6d03018060da3c96068582d6c081202a5e86eb039a3874342eec88d00244e060ce4ec006270272108bda300c07820306606ea02e44087002b8f06c0046f1060c02b980a8002ba4060bc306006990367e0a5002445065e03870074102443885003d08062b8474c060ae2c4c083d02440888443c78061f824ea08ba632c7072303c00064142f9e8a56024ea0609e3ee406e702b7d080d0319206220342c07fe03058091082520062704b90065b826640a2002ba4073e03454868042d43880b831c8060863b10063c027840afd4304f86e5032a00663c3b56080a825050607a4c2c07e90242d080a02a348607439f006e402ebe096b8242a073bc41760606c2b50087a0365106ae035ac060662bc00ba0027ac869303f7e060602b6208b3e303c066183030073a42d2d080782a3007700499506054241f880703168073983720061bc2a2309d80310b060e741a007038241b0a2002b3b065683596462c447700840024c0061e0382a07cb024bd0af802d1e0603839cc069002b50080482940078a849430603026e208520328806df03498061802ffd0a6f82550061604050060242d9008a402f5f868e8341a08e802a0e08340240a861b44c4a065d02a1508e80328807350300c06012310b092802b3e061c03cc90645025f80a8c0339006c80330c06240327308abc240186dc0
  | 49 => 0x3df84a200258007620422c07800264008ca035ac065383c0c063f62bbc8906c28ec094804734063f0257a085403480063ec4120863ea31380ba00277e065403a4c07b602cf7094203528066b831f2077dc3720085282572863da5244065b8285c098402bae87e9031ec072c030608999035c40675c3a3e065b826490ad4030c0076203de0063c6346b0850825be463c24f60077b827a80901e2f1606e2440200743a2ec208800256507bc23f18863b42ac008880416406ca831da070802b9d0ccf02560867003e58065102cdc0912031e0068103aa7077943118884d82664071e04cc8066182b9808fea2eb3077883900070382b92889d02cd30654048a807c80255609f602d9c0697833c00651046230985825530652c3fa807b842640097c031ce0638040e60637e2b8808f102d90082803e3a0637826ac09d8037c8071b031bc06372329e09f302c4c0636e4884066c02e5188ca02e9c8636831b6088802b7d89d382545871c04fbc063602d00087a02b7a077403802866e435f709af82cb8065403ec8065a0253f8b376373806350348006c6037200889025f807180436988dc025e6088202b6f863444ad006342315c8933025380771c3cb407800281d084503a2006c4839960648c31a809ed02533864f042f7063302ca60b6002f6a065403198077043138084382c880690c4ec0065b8252d8906035670924031920631e2b5e08f342e680678047400631828920a8c02e0506ac035b38714039c30870026700630e39ce081f02a780946a2e6f86468427b063062b538a2002a3007ae84dd9063002520084003bb8062fc333006aa42e680abd825f80804039c0064982f76083f02ff406e003fc007aca2eb408a002880062ea4a880711025170954c2b4587a103174068c4381c09d802c82062de438a062dc25128b5802e59062d8316e062d63d08092902df00656445c007698250e083c02b3b070f04071072603057083b825f807ff84494064082509891633b88068a03600076802c4c0a3b82506864004aa6065883594083a02b3086bb8315c07b002fd50a350273c062ae453c06f9025b9083903b100766838ac062a62c4c08ac02e9e070c040f8062a027de0ca802b260629c387006510378c0870024f9062963e6288af02ac008dc032dc066f03d3e0628e352808e6424f487a4e3da406b8824f30964038460628436d8063c0314e8a1882a3c067c03f00068582c5508e4a3084079a0313e077d62b148880024eb87080619a063c025e6087602b11076203b10074402fd009378308406266396c063d82b158a680307b06260355206b3a33ae0a50024e2868343d86082c825e608e163480062543b1006252385e8831824de087003ffc0624c2688083103c1e06388384006b402d640bbb024d986242417c070502dc6085e02afc0623c3a800798034bc08fe827b40658044e80669024d38b2202f97080d032a0064bc2c14082e832a0069c442a68622827060a5c02eec0746032a0062223a5308dc826ca0621e4980075c0262508ee02fb2062184410077402aea882c824c7875b43f74069a82e2008dae35670674832a00620a2df78b40024c306660432f06af82fbe082b0
  | 50 => 0x47ee066003498097402dc6065fc35e80804033ae0ab0027900688052a5865f4263b887f038ac081f032fa0675c30ba09f402de1074803fc006b5826370ab002c95865e4441006f303c8a087d82c4c0675c3e040915026328932a2fc106ce043800672036b0087c8262f883e847a08679826e20a680357c075003498067802fb98b5e02ba4065c64050067202f6888f20388e07638372607a1c2f40087a8278d065ba5a0006d9827180a0e02e9807e0032dc074403149087983084065ae422c06bb833780a8902faa867c832d6065a635670adac261d865a242f008928261c09d8032dc06dec4627869002fa308778261908b8040f806594261789990421e065903a200658e2d8e0a290272107620488dc78003018087602d8706d603450079d43bc4092a8298e0657e473406708276009ac032a007df03e5806ae02db8093c0361b0657241a2069f0260a0b01c2c61073f032b806d443f4808f702607066cc49f007e90281408b2031f5065603f3607ec02fda09b282602879a44380065582e6808720353d065543c5406834311a8d20025fe0654e3b1e0654c2d99097f0366006e8834bc087242c4f8870828ef07b215a0a8654025f808a60348007ce039f00653a3138092402d9006d0c3f00073b025f38b1c0310b0653036d806720406c089d027a80708044e8079682a150ac802c4186b283cc00652231d5886d82c5e07e003ffc0777025ea886d038f40739035700666c2c3a8be20282f0651252d4067b03138086c02df00650c384008ac0310b08af026a606e4046e006a682b500a74632e6879383480066602e4409a003450064fa448e064f825dd0a1a03720067783408064f241640aa2825da073603ae60792025d8889802f5086cb84cc806960303c0868826f707d3642720804025d409a6034fe064dc367806e1036240a17025d10666041a0066f02f76099c030dc866183cc0082982c1b097202df0064ca4fec064c825cb086602c1789900369d864c23790086582d5a0703843600661825c68b40033ae07080325e0780034e9090d025c3865f446d707cf82c16095a02ec2064ac3c78066542f328a69028b0078cc3e58064a4293408b0046e0064a03996067202d480ac20267007c4042cc06dc82f88091562d5d06494399007f8030bd8861826820648e5994072f027f908c402f23878a83246064863250095102f4006db043bc06c4827ba0c1c02d1e06810367686bee389a085f82f40064763aa007cb02b500912230ae072d03c54066c02bf109d8025a887c0854600646826640906036ac867c03234072c036a20ae4827060645e3a92068d033c0085d0359d06a503663083a02be689900259f866344e780645026be0964e336f087a036d80644a2f058898030180794044400644426a30a8c031db86d683f000660034aa090d425968643a3eb2089a0264008dc031188658848a806bf437b408880259207e003a760642c25908b940386d0642832160678033ae0a0502af00642247fb86b28315c085802d1e074ac3210080222eef0a1e0273c06416516007470258788570307f87bc0363c072602e360856830ba0640a44e8067982d000adac2d3306404352806402
  | 51 => 0x37fc869a03f48076e03c0c0924026fe86a90410a07cc82c94096362d7c876203e700762032600a21827de0847841c306ae027f008a9048a8069b83f00067e62e9f0b9a026f587bc0446a067e02ec208a80325e0715840980868830b108a7826f106d6048d8076b0279f096023738080d835a0067ce38a8092d02eb90686d4a7186b4028140d8002f2b0693036d8067c23e820a2182d6c067be3c8a080402d9008dc030a20769046d7069002d6088a4829eb07c744d800780028a4099c03678067ac33d807e0032a00ae6026df070f2488406a38357008e80331086a5033d20809a2fda0ab70278d07110589806c3026d908a2033d807c5039a806792323188a18330c078ae3db706f9028410c300308b86db03b40067863996099c826d1867824db208e2029d608a002ec2069783e280677a3de009c682c4c07c2c3c600693026cb8ab803c4e067703810076202d410ab782e8006c0040b0068d02e8c09f0c30cf07d00388807f8032f1089d82772069c05d840675c26c2889d03075095a033ae076202ffd0954c32394675248a8069782c4c0ad40316206ac03cc9068943a2f09d8026bb067463c44083a026b98a8c03b88067403e04076202d2c090002775093404614067382a42089a0363906ae040200673236400b32827a80691c3f000834c313808990305e867283a2307bcc37200945027b406d445b8c0672027720aaa02d1e07bc035280671a3057091003b1007080413a8671427600a5003567075d0338a072003624098d02adc86f044a100813026a308ca02f9406704432f075c033e60a20026a007b9c4114069a82d1689b643a02069883600066f631380bd00269b86e224b1406ee83450089403384066ec3378087003219094b02697079804830066e429970893032b208160492006cfc2ec208c402e4d0683440560759026910cd222cfe870383528066d245c008e00268e066ce46620825027600a0503b10068583dbc066c62cf789a602c1007b54447606a682688095a037f2086503930066ba32fa0a4702685066b644b0068a032a009c00345006820377408d002ced088e828d106954548d070082c04090602ce987f6435700738032928af003018067fc41a00669c28380af8038c706698379b066963a92088c8288c08500425c07e9026760942e2cdf0668c49380668a33270937029fa07ff84345c7b002671888b03ec106bf833420667e334c0c570296d06964401a06c902ff409c402df0066743a8007f26367e088982bec06e5c4ec0067b02668897e0321909048366c06fc02ccd888882e170666259940681026640a3e02cca0665c37f807bc03bf1099902661072c03e58089402be008870319686fa844e80664e2cc30a500265c87ac43ffc066482c4c093c646e0068a033240664232d98a9882814074e040b20663c2e050a2c02fee067803c1e07aac2e600aa282700066324fec079202c4c08840303c07aa037608662a36d808e802f97067c03b9c06f78289b0ccc0362406e0833120661e35a6088282bc8068104dee07a88270608d002df0074b042f0071e8345009378264609240444006750276908810397b06608374d082ec2ca38a35029c406602
  | 52 => 0x35f28c0d827c006ca04ec0072302fb508d5031b0069f83f1209c002e5c88d48288006cf452d406c6031380a0e02e59097e034f806f9031a88a1802fac069e644e8069e427b58b7c04176069e034f206c9c39a4098f42a1507d00423607f082d0009a2031f5069d4507006b40334888d18292207efc406c07ce02b500a8c03b97071f834e6069c634f00b88c27a9869c24d64079802f9a0a1402f6a069bc391807ee434bc09f402d54069b652b0069b4285c09240367e091203b8e071dc2e3d09000313987350502807590279f0b76c2e39869a434d4078c0438d88cd82b3e06f4042d407ec02d4808cd0339006998445806ae02ffd0d200279788b80444c06b88286e08cc03fa806c483cf00698a36240a8f02aa8080403d9406984316e0987234cb06ae03c6008a602f8608ca82958077005b6808598278d08ca030f907e9039a8069723a9c098582f7606abc429c0696c28380c180316c874603921069663b1009b882f4006b94456608e6827840a23e325e07870438006aa4316508f70283207e6c4cc806b582dc60a5003d650695034aa07860303c0b6d0277c8694a41dc069483e1f097602e0f869443a980862834568a080299a06cfc49d407800277689dd43e5807e48356706de02e08890002f5b0784055020693027720ae602f40078503c300692a3b3d09bf0287a072c03d5c09060276d88c30359646f604cc806ae0364e08c282b0807e2446500691827690b376393786c10348c0713434294b88030180690e457b0690c2f4908c10313f87e00348608520372009e702761869025fd0069002814099802df00863c38e688340313809a682f4006a6c3d4006ac82fd00bb8035c4068f03b3a068ee3b100a0002a6906a504738881f028c808be035c5872784164068e233ae0a07828b009d803d3206f182752892404164068d8438006b402dde8a7d0274f868d24a98077d02f2e0a5c0306606a1837b008a0c384008bb8274b068c64ffb070e02d9009fc03417082803624068be2dd409cec3600076204182072482a540a7a02dd087a0438bf868b23fd108b98274206a004ec0083a027408a384343506a60438007bc02f4708b882814089404ec0068a02cdc08e803bb806a9034500689a310b0e2b02ad206b4c405006e282f1308b703a200762038ac081182dbf098402734877804ec006888298e09b002dbb87d7041a006c003bc408fb0315c06d20421e0777028380a74030fc06ae0343e082ec3f00096ec289b06872439207d58272a0aa002f160686c4cc80686a34e908e802f400819240f8068642880096d23e040828035c40685e2daa0b5202a6a8685a5244068582ef80906031e006e88342c092f4328e8a5002ae40684e4c4a0684c2cb8097e032a0084303885068462d9f8a80031fe070544574068402aae0b4fc342c0683c34200683a3f4808af8271507b804c9008e68271389360327f0697848000682e2ec20968427d807d0447b8080a0270f08ae039c006a503871874403f1f8a6b0270c071a03cc206bd035670b58030cf06818340e07ea22d8a88dc030f00681259bb06e402922095a02d8708ee036900680a30c78a4882ed406b8045900680427018af80
  | 53 => 0x4ff606c002a540b7c02f4008700396006d503cd20a2182ba406fcc4ad008190299709340396606bf0466207b602f3908fe82aa8099904380070b02e440b58038af06db035f406be235280c600287406e1c4aa606bdc352808fd03f480719837b00816c305809bcc29a307b405a1807f50286e08fc02f2b08160456006e9432898987032a006e4048bc07d942b8f0bb14359406bc035e206bbe40f809510286687bc04920085b02ad20b280305106d6040b007170343109fb032a0085983ed606e58286088f904272080003a590720c2faacbd002a3006db052b006ba0367e09b7e303c0753c35d0093c0373208f78295806b96595506b942f17892a03421881183a14075602f0f0c300306906b8a474006b8828530b24035d0071e83ffc0796841be08f58285007ae03eba08100284e89f60355207a104a4006b7634ec892d02ab7080f44b9007ad0284a09240401106cd835b806f0039a80ccc029220712041a006e7030570c06034e906b603bc4087002efa08f2831e006b5a50dc06b582bf20a0e02ef68991038b806cf0379508f1832340739c4e340767429a00abc0324d86f18384007aa0385b0a218283986b42535808fe8301808f002eec06cb8493386b3a34080a380283508ca03e9007380283389ae248a806ff038f406b2e317e0b4002e6807a804b0006b28342c093002ee186b243d50084f634c98a968282c0717c4b2407a70282a8a64034bc080883a0b06cc03b1008ec8303306b12454406b1028ec0e100372006ce83588079803eaa88eb830c006b0643b78807028218954035e50892846e006cfc303c0a488281e880644ce006c48281d08ea039b587bc040df47a40367e0b460281a06e803e6606c603cc009a7a36d806ae8357608a782ec58a300281586ae25ffa06c48281409ba0357c08040372007134362409e7031c507a2040f8076202c6b8ab0033c486dd8457807080381c09990280c86aca47b80a20028c809a462eb786c10402006ac23d8408e582b260847a4ec006c482a300a2c03c1e07110378c06cc02eb08b9402dc007e00450606e40300608e402ead07e003cc9084003202896002ed406f605ef006aa427fd89fc2348a883a0355207c3e2ea609b402ffd06e64485d072d82db40b640313806a94354c06a9245c00b05029c406a8e3e2e0843c2b1108e10393006a8847b80792031770915027f189d8047b806bd028fe0a65c3b1006a7c438006bf431ec0b40027ed06a76435c8816032460930037f207428384007fbc368d09dd028d106a6a502806a6827e70a24032dc089d03db306bc4381c0933036d806c1c3e120700827e28d15f33ae07990396c06ba037dd091c02940070a4582807f982b86091802e8306a4c3fd80894034bc0999028b007f8c3e04073f82fd008db0453486c48399606a3e32260cb1027d686c00492006a382fd00a8c0352806dc037b007f7433770a56027d2084c0510c06a2c288008d903390083c03cc006dec2e718995c3b1006b9445e4079502b2c0a9e02e6e06ed03b1006b6444e809a8028f80724c40c007f5027c78af80336786fb8421e0705c32b208d682e6c882c84ffb06a0828da090603b10079303504073b0
  | 54 => 0x47ee071e83e820711c30200b0102f2807080524406df833390a02031e007db036fc08e6835480a488293a06f605940073c82d00095a0338888c103d2c07da033df0928833ae072c0485a077e831380c65a313806ddc38b806fe442cc0b6002baa071804cc8083d0292f892703d0806dd041f406dce300b0a47c2f400a68044ac06f18292b0a8c03bc286dc4444006dc236920afb02cee0763c400a07d70325389e8a337206db83900087d83b100ab002b5c06db265b80706829d60ab002ffd0881c36d806f903a7289e70388806da63ffc07e00291d8af803604884803b6a077a03d0809600291a86d9a4ec0088802d090a2802ff286d944e7807d403519892182a4e087004aa6071702ef809d803db30778836c6074a631540db6029c40758649b606d80314a09200417606d7c3dae891503570091f8290d07d204cc806d74290b8ad1038ac08dc0438006edc3138091e83141070844a4487d102fd00af202fdd870383b1006d624cc80ae60290406d5e3fd208f7029028b000334507230474c075cc2fd6899c02ee0088684e7806d502b7409dee396c07f5c36a806ec4375f0b52829c407740532006ee8312f091b03b8806d4038400a2002fcc0aaa02f4006d3a524406f002ed4091a031a1083103b2f86d3234eb0b70037f20730043ec06d2c29a90ccc03a9806d28369606d263f00094c029c7086c04e618876028ec091802fbe0798050280771033270a48828e90876244e807cb02ac0095a03f9306d10438006d0e36940ae902b5906e80443407cb031140b4602fb387bc03684082d436e4894802ebc06cfe5828071d02ec209a2037e6095a0367e06cf632500a190310b06d99516006ea029a00cde02fa906cec3b0887eea42720913829c406eec42f00888033300a6903a9206f6041640745e2fa20a60028d2882a44dfd07e9028d1095a041a007540366c06e6434bc8bce82b0208280459006ccc32ad8911033dec6cc84cc80828c2f978910828c9876b0594c080a02a300a1402f94089d03660075243c1e090f8381c0732c44c886cb428c38d140373806cb0365a06f603e040abd82e9806caa48a80826828bf09400327308160492006ca23b100a80028bc085e048a006c9c28ba89cea3f9306c98381c08ee02f828b9a02be306c924c5986c9037f8094202f7f06fa03b580824435700bd102a30074ec4c2006c842e68094803fc0094383ace06c7e30ba090a830d507c0049d406c7828ad0bc4c33d806c743e10079803f360988028aa06f3c468c0a2c028a88a35032d486c68457806c66364009c9c28a5887004b8d06c60303c0a5403cb406c5c3e2806c5a32cd0b1782f6d06c563f380763832a00af00347e883a0362a0866a3138090682958072106db006e88289b09060348a8882038400804035d389c6833e40777e3f2a06db02e680ad4032be07498400b06c363ae98a5002c4c06c3245fe08700296a0a65c39c006c2c46e006c2a32b689d8029400984c446d87800288d89030403b06db03de00747c381c0cb70293d06c1a439e07f8030a8096c02f4a86dd83db308dc043d009018288606d604bcc0727828848b2c032a7881a83b1006c06310009b503a2006eb0
  | 55 => 0x3ffe09d80345006ffe415a071702dd80f324348006ff83b7c06ff63ad10999032a006ff24eb6092d029fa09540396c07ff045c006fea34788a5f029f708e98540006fe429f5895304272078883fae07fe030f20bd002aa80816045f606fd839a80a19633ed06fd43c6008c2836308b4002dc606fce589806fcc2b11095103dc9889d03b1007e0033300bb14324f083c04a6a06fc029e80b2e030e406fbc4578072e44c4a094f82aa806fb641300a5002dee8a752362106fb043140804037e40a09029e0886044bca871282b500aa403aa706fa43d08079263b100c98033d806f9e412206f9c323d097e034530904840ce08b383265094c829d7878dd68a006f902a8a0aaa0368d085e037c807f80362409a0033f306f864d2306f842fd00c3c037c807ce0396006f7e3a920be002c1006f7a49d4090602da2094a037c8070f048ab072003602099302c4c09ee04106079982d090a0fa438007710417606f6630bd8b2502ab706f62595507f5032220ad4030ba0735037b0085a43bc40a0e029c107980555006f5429bf8b4003a7d089d03c5406f4e33ae09468402007300459c0715829bb0c6c030af8896039600753042f90a2002b3e06f3e510c094382b980945034260711048d80834035280a0ac2acc0857447ee06f3032a0097e03a6807080438008340341e8cc002ad20724c40dc0741033c48a7943f0006f203cc00855c347209c4029aa887005b6806f182a8a09420309a895a03f9006f1235d38b36031fe06f0e4440084002a810b8103f48071c83c2d0708c4623094082cdf070544bda0853829a00ccc0309006efc42a806efa35ca09cf02f9409d80483006ef42d6c093f0439207ed0377a070bc32500c090299886eea55c807e903528093e031e006ee43ffc0984036a2093d82b740705c56a007cb02f880a46033f908af0376e0756c31f50acc831e3078f04dec874b82cca0ba0037740703839a8070803e670a8302d5a07ea044e8088b0298989f40371106ec057ea06ebe33220a1402986884e4454207e902ac00a5c03f2a07548375c0717045c00b1302af00729c46070718831d10b40033e28773837560972031930a410334447000589806ea0297c093803066097e046ea8738033db0937834bc06e9649f006e9429778d068384f07e0038f4088803c2f09368297486e8a4d58084a831800936034d40746846e006e823ec10b6d029700849c407a06e7c2a300a0e047b806e783bdf06e7630548cb702a3c080b24d8007500366c0a56e31e0073503f300848433c4893382ca007080543f08a002a30093303663084783aa407440373c0a558341a07c084bf0070e02ae40ca803288070603d6807200404d093182f4c0804045ac084602b9809f5a33b5882a0423c06e46303f8948c2d24088d65be6c78182a0c099c03e0406e3c37200834033ae0e100295506fcc405006e343f00092f037f2070183bb80843c34aa0b4002a3006e2a573006f782b2c0ac0c3b10084303900079923643892d8319207de04aa606ff02bc50b04037c806e1845c006e1639d50a5c02a0f073f047340a5a82946092c03027081f047c1074943b10096f0294308820403406e0429418bb80
  | 56 => 0x4fec08e802ac009b403be2071fc3dc6873503d2c0bce82c4c071f652b0075c0334b0bc803738071f038fa09060342c097e830d807dba601087ab82b98097e0336f0a8c03ac8071e2381c0aaa03ada073604c20071dc31380bf403561073303db3088803f000a5c02d3f071d249a00889830cc0b7c031cb071cc4458071ca3a5c0b9002aab08e9847fb871c42aa98a0e05358074f83ba007c2033ae0c5702aa688200472207488352809d00348007a805028088743ada09ab02aa2071ae5312081f02aa08aa04354a89b883d5c0744038e0097883327077b0519487e902a9c0d080364e073003ac807a643ffc0aa28330007196424808cf42a978a5603a20081d052440747c370b097682a94888445190071882e7a0a4063ba3071843b100844238c70c4e02b5c0783c49d4083403d0809e403534075403a8008cb832f10bbb02ddb072e460a2073502a8a097403d08088203d788716a384009738330c09d8044e8071642c700d52037dd0716040e00715e3b8e0a0502e680715a555009ba02b3e09f6031968734844100715241928b3282a7e087fc421e080a02d090acc0448e073e03fcf072c036240b5503390073004b680739837200a39e318c085e038a00a2003516096f82b920730c6660071342a738a2c036db096283de00816031850b22032f1073504bf0072d830840b520356707b783d5187122432f0b0582a6c076204600087c02be00a36a4380081f0467a07116317a896c82b8f09b405258072902bf20a4a03b64073d846e00771034ff8c43830180710641f40813037b0096b038e3871003d3e09894388c09c002a5e870fa551407cb02ca60ccc0316c887903a20074f43b5609d803c1e070ee4eea072482b110bd0034f0881103876070e6410ecb9dc2a558804056a0087782a54096803330072304bf008100378c09678323408b3844e80778830600a3024534870d0386a072c0315b0ea002a4c879844c8d870c832c4096603870070c43be808dc03e820a7302a4808e805748070bc2b500965034da08ca0461407fe03150899c0347e8776448e608b202a420c39c314d070ac4380072004920096382a3f070a64a7188ac02d870abc03bcd07ae845d20720031460a2b432a008bbe466e07cb02a390a1e040f8087003d0387092368d8c0602a360708e4c970732034980b7c0390307088384609a8033f4096082a3187230645b47440381c09ba03384091b038400707a367e0ba1032a00707641a007ab82b6b0bf403e7c071e844e80771c3b10099902a28880804d5808b802a270aaa0312d870644da0079143b1009a002c6a093604cc8082ec2aed095d03f4807058382e071ac3d400cc302dfc0705248a80705036ea0afe0312307e903cdc886c434a58b28030240732c4ec0074402a198a90037cf89a2038220726035a60991039e70703a5dc0075302b080ba00328807034381c08c4041640a2182ad207b6e4176086a0311889ea0368d0702852440762031118ab002b800869452b0070202ac00a640473407a5838100701a37e60b3702a090802046ea878c03570098a03b940701040200867c32340a1e42a0487bc05460088202d480a6403234093403ffc07254
  | 57 => 0x3bf888b3844220792036be0a794343507e90488a084902b7d0b9a03441073f4432f075f04e780a6b032a00762043a608fdc2cc10c5803658873e84a40073e632b58b40035d0093a8532e073e02b7409a803cde08c0039f0076803b6a0c9182b7107ccc4d700753035f289a703bf1078f0421e0b1ae32ab09ed02b6c873ca62700754834080adac348008af03f48073c2398c0bd00341a073be493a081f02b668c30040ce07e4839de079e03cc90ab902c4c084404ad608ad8323409a40374a073ac57c0077c4363a89d802c1609000437c084302ee18ccc04879873a039d207a7c3b3a0b9102b5a8752450dc0750038f40b040368d0739439cc08e68394ecb0b8318c0738e589807e182d4809a10362b8b14841d007386328b89a0833ff073825fa0073802b500d1dc3552080403e5808880410a09d802b4d07e00490c891203180099f037f20778847ee07c5c33ae0c4d432a0092404830077402b4709e204590074e04038073623e040ca802b44083e046e00735c33ed0b154361507358474008f22385e8a5d02cd3075b4632d083d02b3e099c033d808a6039a807dd043800aaf0381c078604344079682b398d380394c87498448e0733e3ffc099a8339007c244812092d02b350adac3399090004530076743b56099982d2408a3c5ca40732c2b3089f0047b8076203d2c083a032618cfcc2b2d873224bcc07c083b580b40033ae074e03e6288dc038400ba002b29079ec50b8074b833300aaa03ff008e50398a0730e33f4099683a200860a4e1387d882b230c78035670730441d00753047dc0a6282c4c072fe49800a3502b1e899503a3e079184d58072f639880a2902b1b89cf04a5a072f02c280be203c600818039780780035e08c0603600074e04e34072e4370e09930389a083504056089dc32420bd1c2bf5072da6789072d82b1109d80323e889d041d009d803d0809c3033ae072ce4600072cc31380c74435d1872c83b1007d4041760af002c4f076d4594c092702d5a09900396c077d04bf00759035ca0b3282b0509d8042f0072b42bfb098f042d808550474c0768033ae0c3002e590740447b80859835670aa003b10072a43af80899440f8098d82d90080d857720729c2afa8c00038d608988394e0729632228a58c3b10073f051600729031800d140321f08700408487404408309e702baa078a04c900a5602af18a57239468728044c4087003528098a82aee8896456d607278381c098a03e4d874283c780727237760f0002ba407ce042c60793835ca0a4803d68072683e010894c320d89cc02f2ec87005b8c07f802ae40a53e35fa08dec46e007434359d0a6803378072564a60087602adf8b7003a2007b28392a0765c4ec00a5242adc879144bf0089282adb0b220333007244532e07cb038cd8985830fc0891c42aa0723c2ad68b415459c082903e7007c6231f88b6d02be007e005e740723035700984031f507c9839180a2c039d50af802d1e0722650100744030f0098303e04088f83f840738033220bd0036000721a475e072182d5a0db603a7287e903b40072124572898182e1a086c04829088e02eb009cc0375f072084ec007a5231e38b4002ac1893a8
  | 58 => 0x3bf109d58304e0a2004aa6075fc2c3e89d504506085e04380075f6339c8e2b02dc00777452d408e8035160a3203399075ec483008d84465009d382c37075e652b0077702d000c3003e0409cf03cc008b20366a0a0503cc0075da4ffb077702c310bca0338e88c004068075d24c4a0aeb02ed40783c4ec0092102c2c8acd0373988088504908ac033878a9502c2988d544e62078a8327c0b4fc43ec075bc3ae0075ba37320e07032dc075b64fa0079e037b00ae904164078603ada0937836a20aa042c20891405898075a8317709ce03379895104920075a239f489cd834f20759e4a440a2002c1a8d20038f4075983d2c079804a980a0002cd3075925e74098402d480b340336f0758c4bf00758a371b8a9d0336f09a2048300778830408a18047b808650416407bc0349c0c2b83018082c854600757837200b76c3364876f83abc0a14038ea0ab002c0a07aa059940756c35700a0e03ef588ce83ab60786c381c0cc3036ac876c04d46075602cca0bbe03e5807e703f9a8801042180b4002dfc088b6447808cd02bff8af8038da877885e800754e335309c682bfc8918e5208086102e9e09c6041a007ff83aa407e5443780db602d1e0753e47340753c34c50b2c03e58078883f8709558375109f90324007b705e93076982cee0bf4033450a0e03a98076d439a80a87034bc075265b2d8768032a00bb8039b5875203de0085e03d860a9342f5507900493e09fd8323409f403480081f050d307a4038bb8b2802be6097984ad007d042cb80a91a4bf0075083a860792c33338bb502e83092405ad287728367e09f603330074fc4800090483a020ad702fe2076c05208095a02bdb8a56038ac08c583f600783c3a840aa4036a2075974d58074e82f400fbe0332587a103a74074e24fbc09bd8321c074de4c04091802bd28ab9036c908590462c07f80331e8a8cc2e2c08c34573007bc02bce09bc04734078f045780858038c70baf02bcb0762046e0076b03e1f0b3523a0b091783e040906034f00b2002ca0074ba5ffa074b82bc50a2c04050092403f00074b2388d0a89836d808dc04830074ac2c790ccc036b2874a84b0007dac3d470a0502bbd876844cc80a02032a00af8036240749c48a807ad044e809b782bb90900049c287f382cdc0bb8043ef076f83a4a0748e32ff0ec4031f80748a5028079b0378c09ee032fb885303f25890963a4589b5831e007f205e800747c2e4d0a84a369c08f703a3e0852034e90a3c0396007d7457ea0777031ec0ba6032f10746c3a3807b54441d8d6802cb807620498008f702ba589b304623078404bde0745e379e09b282c9d0ab004e0c083402ba10ac803d1d075e8429007ef0385e8c0c82b9e07a804995084f0389a09b10376a47cb8417608b8c3a300a7fc2d90074425f40074402b980c08034560987046500743a367e09f0041d00762046a8075902c4c0c9b4427b087603a1a0742e3d080a2002b90875905b68093302b8f0b64032d187d2045c008a0039378adf02c4c0989443c20741c369009ad04164075904440074163b100d5002c4c076f04b14083d0343e0a7ae3a14076303a0809648384009ab82b83084a065b807ae82d000a320
  | 59 => 0x5ffa089d02d000ad5e3c0c090003c00077fa3d860a5f0381c08dc04be4877f4307b0ca803dc2077f04a40082e041450b39c2cf8877ea4b000a4a02db40ac60347587aa057c0077e243ec0a3b02dd20a0bc45f207a10309a8c64049d4082c83bee077d6346e8c698346f87b345730077d035ee09fc03e04093e03f4808fc438298ad102ceb077c66120084002ce98ae603b8808fb8466208e8035980a95037c3877ba4ae207e1838400d5c035d0077b43bdc080f445c00b6802ce2077ae510c09cf0309189f904038077a847dc0792c3d400b3282cdd8ade55898079202dc60a3203ed6079a84ce007eb43a020cf602cd90894045c8088b035d30b6d039f1879003bca08f7c3bd40a0fc3528079806a4287ae82cd30c000344b895103bc4077823bc40c30043800821a45ba079682e050bf4038040912040bf079ec44e809f482ccb8777260a2094382cca0b2c0344107dc847b80954037fc8a68032a008f4c4da8080a035700a2c046e00776041400775e343a0eee02cc28775a4fb0078c03d080a8c03bb80823840ab893a83d0809f182cbe0886053ac0774c2cbc8c6843d2c09480444007da0375f09f0837b007742571088ca02cb80dce03846078a83ba007c804d580ac402cb5077364590097e034080b5c039c30806850280772e362409ee8331808f044ec0087002d6c0ac26421e0883046e0077223ab18ca802d780771e5e8e0771c359d09ed039e407a083b8e0b280341a8b0902ca788a605d0007b48341a09ec036f609cf0408487b003c4b0b5803aa4077064574077042ca18ce9447dc07a103b82078c03e820bd002d5d08fc0551408ec82c9d09ea0367807a505730076f23f360b6d0301208ebc4830087f02e200a1e042f907918448e081c03b800be502c95880144e42076e038f40d5c03402076dc40f80937e37b909e78352807b0c619387d282d6c09e7039948b4003d7407ddc33fb0b2c0357907980555007ff82e8c0be2038c4076c4421808c404ce509e582c880783c49d408e8037200bbb03a02076b8474c076b635280b5002c8389240536f07bf030960b7c04ad007db83d0807a0437a28ddd02c7f087a0453c082ec35670a2003fbd076a049bc08e5c33e60a41032a0078346540087902da20ab5633e2899903b4c0780041e00a1803738087004d1c0768c2c748e640379387cd83ffc0768641760ab3c37b007bc04fb008e382e0e09e0033d808a0c4d3d07fa43b100ac802d5a093025358076742c6b8afa04506076703d8008b803e040c6002e680766a505c87d703d0809de033cd876643b340a8c03a530d8202d1e077bc5676079682c6289dd03f84091b04c920765633c68a5003996087404c8807a402ec20cd5c34fe081184578077d0429f09db82c5b087d84d674a8902c5989db0417c0764047040763e3f000bb802da508de45064078a82c550c600427207634419f478003c100bd3032ac0762e44f6080ac3cc90aaba3a9808ca03beb0948033b18a7102c4d876227620080e82fbe09d8033ae08dc03b100899a375f0aaa03528082a04b780777036000d90039378761043a4078c03e040b4002de1085e049d408da82c430b0c64050076044bf007d04
  | 60 => 0x3df087a004f8608dc037120ba00314d0975e4c4a079f82e9e0b0364980079f44494087003b180c3302dba0992e53f20819c36e10a5c03b100850845c009426375f0b01c2db587d046ace08b50302a0a2803a3e09b40420a879da41640a77036d8079d64ad0083402f40110403b08879d03cea079ce3ffc0ab4037b0079ca52a589fd836240a260354788f60492007bc03c860afe82da809900542a084d82da68bd0049d4079b843bc08b2035408cc002efb079b25730079b041640afce396c079ac3f48092043ca50b9802fac08ca05cc7079a42d9d8a56044e809d803cd207b0036be0b4503be808b004c0e080d02e680ccc037200799455500799246d70bd002d960814a46ee0ab002eb00af9a38fb87c084e78082ec42f00a2082e50091d45aa507ff82d900b940421e07ae83e700860a40560d2d834140870046e00797436ab0a6603dc208ad04836091bc380e0ae902d888796a6ae0079682ec20b400385b0a5a83cb4091803bcd0a1d83b100795e4cc807c20351a8ce403e3a079583f0007b0c3fbd0db602e83082b44e78091982d7e0b0a03cb40794c573007b8438dd8a500311d0a6804c9007cb035280af3248ed07940456007c5c350c0c2102e680793a52440a80038f40a1a03508887003c9c0a14c43540b5802d7207b405e800792c30f90bcd038ce8916841a90792635018a1883e7008430589807ab82ec20e658377408f003c9007d6449200a178319207a805be0091502d678a1703f930804048b40924036400bf582d64891444bb40790833e40a8c03f9308260419587902425ece880301807bc049d4078fc39a80be0042cc07a58414c09ea034ec8a1482e1708a4067e607ab82f640ab003624095a04c80082443a890b8d8384f078e6468c08a302d558c1803b8e089d04410078de52b00a1282ee0078da4b96097e02d510c7e03e58078d4489007a343a8c8b14834e6095ea4c6d081842d4c8afe0440708cb83c6607bc036240d7a033ae07f305f40078c03b7c0a10034d407cc045ed0a5c0389a0a0f82d450820c58280863433c00ae623a7d095a03fc0078ae34cd0b800365108700627007ab82d3f0ca803c6007a583c54078a2479d0b4602d3c096c049800aaa02e680a5603c1e078985b680789634c28a0c83450090b44dfc089d030ba0b6003f540788c3e5807ad046500e0702d33078864c3f8788438208c7803c4387a083e040960039960b6d033a80787a5ab4078782fe20a96038d90a5604308083703d080a50036360786e508007cb02d288d93e3874881b841d00984c42f00a0882f940786256610907836000a08034aa083584ec00785a386d0cd002df6094384ad0078542d1f8a0705a1807eb8448e0888034a30c0902de108dc04b3c07b6036240be20362407f6844d00948041fb0a6002d180783e63420897031380a050385e095303f00078363d908bbb0399607c744dbe083282d120dc8034950782c412087e9043ad0a03837c8078264cc8090302d0d8bf403d17c90004cc8079bc348e0a5102d0a8ad405e7407a102f760a020427207a583de0089403e1f0d06831e0079fc4bcc079e03de00a0103b100780842cc094f234838d5c02d0187c00
  | 61 => 0x3ff80b3282f7607bfe5aba0835835280a8c03a200a29046620858c363c8bd003b1007bf2502a07bf0302a0e880444007bec41d007bea4c4a0a8702e77094804e61894b02f370ba303d0808278558007f5c36320c1602f4009dc84d7609048336f0a520436387bd444e80803444c80c630352807efc4c9008c4037b90ccc03db307bc83de60948c36c34a8c0378008554741607da02f880a50036240b0503de0082503c1e0cc3037b0087005be007bb42f400c6003bf107bb0430808d6040f80a89032a007baa4d580a0203c1e0b2a637b307fc04d0407ba240f80cf002e5c0945c506407b9c31f50a8c0502807ff83dce082ec3b100e7902e5788d404fec07e60379e0b1a0360f07b8c4cc80af803bc40a8002f1607d205e8008d302e518b72045ba09438438007d1c3dcc0a9503a0207d7453ca07b782e4d0eb20360489a6840b007b724b140b2583738082004806097e02e488a4903f4808d10599407f80375f0a488310b094145e8007b602e440ca9e40ce080d041280984039d50cc682e4107b564e0687cc846e00ae603bc287b503daa097e03a300d2002f7007ec45cd008e802fd00a7e041a0093f042cd87cb042f90b130396608ce04ec007b3c2e368d5e439c607b38468007b3644e80a44831cb08b80599c0b6402e320abc035e507b2c49f807e5442180b940326a0a6244ad007f802e2d8c800491707e28474c07b1e35de0d80034c807b1a53ac07b183a380b85635da88f643f48093b441640a41830a2083ea6ee8084902e248a4103c00093a83ffc099c035d38b1bc396007b0253d6083e839180c4e03918081884bf007afa45420bb802e1d07af64a98098942e1b8bff4444c0862849d407aee35c90add02e188b4005b6807ce02e170a3e04c5f07c48482407cb03c8a0db602e1407ce047b208c703e1f0b2e03999089d0429309ba03d780a8002ee0080405fe807c3832460cb2037c80936044a00851a39918a3b83f4807d4c510f885f830840cb703d0508e683d620843c407a0b154301807c746540097202ec20a8a035b087c504ffb08ef2406c0b2982f400a0e0479607ec034980b5e047bf881f03d5607aa637200fc00323407aa257fa87aa0393c0a38041a007a9c3d5009324397b0c1c8352808c2055f807a942fa30a3703e1f099904ec007bfc3f000a368372908c004ca408c102df30e658359b87c603d44085b0552a8a3582df007a7e549a093002edd0bac0396c07c0857300870038d90bbdc3480092f44f32083e82dea0a900405009df0425887a6a39648c3f02de707a6651d0089d03b8e0b3d1427207a6040200ae6037200a7102de287a5a697807a5834740c2403586892d040f807bb43ef80d068396007bc0475e07a4c32100c3c0483007fb0457807bcc428a8a3082dd989480515c0a0502dd80c1c0357c089d0546007c50394e0a2f82dd5092ac5550090602dd38a2f04e7807e4041f407a2e3d240dc643048085504c6807a2838f40ba40357187a2444c58a2fc3c2b8acb03c1e07d2055a407a1c2dca8b940393f0b4003d0e07a16399d0b1c0393847a1264c007a1030840c36036a207b703f0008b804bf00c4e02dc307a064b780927037200a8c0
  | 62 => 0x67e6097382f400b5203c3607dfc5070099003d860b600315c0972c4980084a838400b760516007f9046e607dee37190e700301807dea546007f503e040b5e63f0008d5040f809c3642720af802f3408fe05ffa08f702ffd0a7d03b010a0504ec007dd6370e8ba9038a3082005a18094802f2e0d5c0384607dcc442c8878457300a7b831fe08940496409b402f298d6323e8207dc0502807dbe3b560a7a83e5809b8857e407db82f250b1c0420908fb04140083403ce9108782f2207dae54000804038910a7903aea8845844190ac8040f80ab0032c708214646807da035dc0bc1e36f609ab041d008e803ae30bf803a7d0874c555008b802f178c900487987d9044a007d8e41f40b5642f1488f805550096a82f130a7603903090006540085f23ec10a7582f1009d38493a09ae02f0e8bbb04e0c07d78408c07d7642800c8d02f0b884e4582807ed840560d200396c07f183eb8096843acc8c4e035c4080405b8c07d6433540b44042720b05843f207f80381c0b040386d07d5a5a00088c82ff40ea003b2507d543eac08f4049050b648303607d4e59a909b7c38400a7103e1c086f84b3c07d4636cf8cf302ef98a854535807d4035280a7004b7807d3c499507d3a3ab60c870360009740491007d343a4e8b9a03cab07f30497a0b13036c50b640305107ddd66d5096002fbe0aaa036c189ab0421807ec052b00b4c8385207d1e4dc407d1c2fd00f0403aa708140459c08dc041b50b3d035a007eb4573009e702ee60b4ae381c097e052b007d0a3a9f8ab00328809af85b0007d042ee18a6b04dd9088683e820919e39b20e2e031ad08dc0528007cf840680a6a03bb80816043b7895f43c8c0be802eda07cee607807e782fd00db60430809b003f5107ce636a58a6883b1008ec05d8408688331e0c7e037f207cdc4770081004bf00ba78330907cd648d80bd0032730a6703c7c87e90550207fe03fe70ae002ecc895c455c8084302ecb0e4c0418b0869c3e6407e543e030c7b0357c088204eea080403a800ac803f2a08e90423c09ac239180b42c330c07e24744007f082ec20a64037c80a1704630893003a728b580381c0840c48bc07ca437b00d8543d6687ee8434408ac04c4a0c8002ffd07e00548d0958830180a62042f007c944ad0093003c5d8b8b02f760ab0048ae07c8c31380a610462307e9057c007e003ac30dba82eb187c8253ac09420380a0b3de3870087d840200956442cc0c0802f7607de0627007c7431770c780421e09c603e3a07efc36710b3c4487987c6a4dd007c682ea70da40396c08e3046d7083c449d40a5d82ea408c0053200954032e80bbb03d2c07dc84aac08e2037a50a7642e9f8a4b0632d08928354c0a5c0449407f203e2807c4a3c4b0f8a02e9b080ac4f68085e037ef0ad404770083a04b000951c365c0a5a82e968a050621607c3832340b376365889510471007c323c2f0a59840c207e004e8f0960030a80d7403ca507fa83e1607e6c4ad00ca802e8d87f3051b40a2c02e8c0ca803c0c07c1c50e507c1a42f90a5783534094ec4868081902e878b342484b099203fc00876039960d0202e8487d946507c7c083a800ae60364387e904ad00aa40
  | 63 => 0x3fffc980042000999c38000ae402ffe880af7ff808dc034620ae603b100999041d00924041640bdb03c5407fee4aa6096f036d80d5c03bf8881604a0a0846c432f0c3002ff5886b05e800997833ae0b8be4176081f04cc8085803bf10aa782ff10d140545e882f82fef8b7c04a7907fd04ec007fce37eb0ddd0345007fca54600921039840aa60417607fc4492009f00496c0ba0030ba0825c5d3e086882fe68d9803dc20a5603fde07fb63d080b49041d00816459bb07fb030de0cc6037dd0a05044e808b504d580b8702fdf082ec555009e64345d8aa303ee0883385d8409d8037d60aa282fda89d804fce0816036b40c30046e008b383fcc088b642f70ea00319207f8e50b1081303b658aa104bf007f883fc60990c37cb8d3c03264091c06b94081002fd00c600396c09cf0527e87f7a3bc40ad703e04081a04a6009600342c0eda83dc208f703fba07f6e4cc80ad4030f008aae59100a71031ec0c24039c007f644c8007f623ec10b8083a38098dc5be007f5c2fc28a9d04a79091904503082ec39d50d4a030fc08af05ef009060394e0ca8037b307f4c3fa80bb803bad8a9b8341a08380610b07f443b100a9b03f4089de8416407f3e3b100ea00394507f3a5460083b832460dc803fa807f34488407f3252d40a9983090091604a360a20030f90b7ba4065082485d0008c4638e00b2c02fad89fc05b2d8915030ba0a98042c6088f04bf007f1a46230e2e02fa907f164a2807f1439330c1c0416408aa84aa609daa39180ae903960086945fa00834030840b7863cb40ae603f8408e683fe00a958392a08ca0604007efc2f9e8dec03f4807ef83f7e091204abe8c0902f9b87ef2521a09c303ba00a940378907eec5710881843de00e07030fc09c184a0c08a7830570be02589807ee03f72081c03a140d2383345091005ffa085983cc00ac80377e87ed4489009cc03d748b7382f8e095a058ec090f02f8c8af003b7189828468c08dc043d00af504164082545ac9080d02f880fd80377407ebc3f6007eba475e0b88037710802056610a4102f838b2203d65095a0510007eae3dd30bbd0312009d2e5af007ea836240ac2042870862844a189e403e628cab0320a07e9e4ce407e9c41400c5a43b5b084304530097ec37628c100324f07e92718e47ff8303c0a8c044e80b4003f48083043b538bce83b100936649d407ff82f718d80047b808dc04e9c07e7e42720ad402f6e87e7a54600b9402f6d0ce40375487e7452b007e724a5a0a8982f6a097bc555007e6c33c00cc00473107e683f3609060374d8db60363007e62532e092d03ada0ad40374a090704650097a43ffc0a878302407e5670380805835700b6823ff009d80431409600389a0b5903ada089d055b187e4836240d140373f87e443f2407e424be70e380381c085bc49aa09ea030180a85043bc08020524407e3638d90bb08310b0bd00519e07e3030f00bd1c4c4a07e2c483007e2a40b00c9f03036081405be0092f438c70ac803e2387ff83f120a5603f1c0c1c82f4a884d05eec089402f490ca80372a89c744af4080703d178ae0040f8085ee498e0814836a20e1003d3b09d80429007e0642330a8082fa0c7e02
  | _ => 0

private def unpackSigma : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, bits => bits % 262144 :: unpackSigma n (bits / 262144)

private def sigmaData (i : ℕ) : List ℕ := unpackSigma 512 (sigmaWord i)

private def sigmaInput (i : ℕ) : List ℕ := (List.range' (1 + 512 * i) 512).map fastSigma

private def assemble (f : ℕ → List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, i => f i ++ assemble f n (i + 1)

private def checkInput (i : ℕ) : Bool :=
  decide (sigmaInput i = sigmaData i) && (sigmaData i).all (fun y => !(gapMask32768.testBit y))

private def checkInputs : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => checkInput i && checkInputs n (i + 1)

private lemma checkInputs_sound (n i : ℕ) (h : checkInputs n i = true)
    (j : ℕ) (hlo : i ≤ j) (hhi : j < i + n) :
    sigmaInput j = sigmaData j ∧ (sigmaData j).all (fun y => !(gapMask32768.testBit y)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [checkInputs, Bool.and_eq_true] at h
    by_cases hj : i = j
    · subst j
      simpa only [checkInput, Bool.and_eq_true, decide_eq_true_eq] using h.1
    · exact ih (i + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs0 : checkInputs 8 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs1 : checkInputs 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs2 : checkInputs 8 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs3 : checkInputs 8 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs4 : checkInputs 8 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs5 : checkInputs 8 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs6 : checkInputs 8 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkInputs7 : checkInputs 8 56 = true := by decide +kernel

private lemma check_inputs (i : ℕ) (hi : i < 8) : checkInputs 8 (8 * i) = true := by
  interval_cases i
  · exact checkInputs0
  · exact checkInputs1
  · exact checkInputs2
  · exact checkInputs3
  · exact checkInputs4
  · exact checkInputs5
  · exact checkInputs6
  · exact checkInputs7

private lemma sigmaInput_certified (i : ℕ) (hi : i < 64) :
    sigmaInput i = sigmaData i ∧ (sigmaData i).all (fun y => !(gapMask32768.testBit y)) = true := by
  exact checkInputs_sound 8 (8 * (i / 8)) (check_inputs (i / 8) (by omega)) i (by omega) (by omega)

private lemma assemble_input (n i : ℕ) :
    assemble sigmaInput n i = (List.range' (1 + 512 * i) (512 * n)).map fastSigma := by
  induction n generalizing i with
  | zero => simp [assemble]
  | succ n ih =>
    rw [assemble, ih, sigmaInput, ← List.map_append,
      show 1 + 512 * (i + 1) = 1 + 512 * i + 512 by omega,
      List.range'_append_1,
      show 512 * (n + 1) = 512 + 512 * n by omega]

private lemma assemble_certified (n i : ℕ) (hi : i + n ≤ 64) :
    assemble sigmaInput n i = assemble sigmaData n i ∧
      (assemble sigmaData n i).all (fun y => !(gapMask32768.testBit y)) = true := by
  induction n generalizing i with
  | zero => simp [assemble]
  | succ n ih =>
    obtain ⟨hb, hgap⟩ := sigmaInput_certified i (by omega)
    obtain ⟨ht, htgap⟩ := ih (i + 1) (by omega)
    constructor
    · simp only [assemble, hb, ht]
    · simp only [assemble, List.all_append, hgap, htgap, Bool.true_and]

private lemma entries_eq_assembled (n : ℕ) (hn : n ≤ 64) :
    entries (512 * n) = assemble sigmaData n 0 ∧
      (assemble sigmaData n 0).all (fun y => !(gapMask32768.testBit y)) = true := by
  obtain ⟨hc, hg⟩ := assemble_certified n 0 (by omega)
  have he := assemble_input n 0
  change assemble sigmaInput n 0 = entries (512 * n) at he
  exact ⟨he.symm.trans hc, hg⟩

private def finiteEntries := through (assemble sigmaData 32 0) 16384

private lemma finiteEntries_eq : finiteEntries = through (entries 16384) 16384 :=
  congrArg (fun xs => through xs 16384) (entries_eq_assembled 32 (by decide)).1.symm

/- Verify the accumulated mass and all three conditions in four blocks of 4096 values. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkBlock0 :
    scan 12 1 0 (leftOf (leftOf finiteEntries 8193) 4097) = (3859, true) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkBlock1 :
    scan 12 4097 3859 (fromAt (leftOf finiteEntries 8193) 4097) = (7589, true) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkBlock2 :
    scan 12 8193 7589 (leftOf (fromAt finiteEntries 8193) 12289) = (11295, true) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma checkBlock3 :
    scan 12 12289 11295 (fromAt (fromAt finiteEntries 8193) 12289) = (14961, true) := by decide +kernel

private lemma checkFinite : scan 14 1 0 finiteEntries = (14961, true) := by
  have hleft : scan 13 1 0 (leftOf finiteEntries 8193) = (7589, true) :=
    scan_join (d := 12) (lo := 1) (xs := leftOf finiteEntries 8193) checkBlock0 checkBlock1
  have hright : scan 13 8193 7589 (fromAt finiteEntries 8193) = (14961, true) :=
    scan_join (d := 12) (lo := 8193) (xs := fromAt finiteEntries 8193) checkBlock2 checkBlock3
  exact scan_join (d := 13) (lo := 1) (xs := finiteEntries) hleft hright

lemma finiteBounds (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ 16384) :
    a m ≤ 15 ∧ (a m = 15 ↔ m = 195 ∨ m = 403 ∨ m = 434) ∧ (687 ≤ m → a m < 0) := by
  have hx : ∀ y ∈ finiteEntries, 1 ≤ y ∧ y < 1 + 2^14 := by
    intro y hy
    simp only [finiteEntries_eq, through, entries, List.mem_filter, List.mem_map, range_mem,
      decide_eq_true_eq, fastSigma_eq] at hy
    obtain ⟨⟨x,⟨hx,_⟩,rfl⟩,hy⟩ := hy
    have hxs := A202277Images.self_le_sigma x hx
    omega
  have hs := (scan_spec 14 1 0 finiteEntries hx).2 (congrArg Prod.snd checkFinite) m hp (by omega)
  have hf : through finiteEntries m = through (entries 16384) m := by
    rw [finiteEntries_eq]
    unfold through
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : x ≤ m
    · simp [h, h.trans hm]
    · simp [h]
  rw [hf, zero_add] at hs
  have hscore := of_decide_eq_true hs
  obtain ⟨h₁, h₂⟩ := through_entries hm
  dsimp only [mass] at hscore
  unfold a
  refine ⟨by omega, ?_, fun hn => by have := hscore.2.2 hn; omega⟩
  constructor
  · intro ha
    exact hscore.2.1.mp (by omega)
  · intro ha
    have := hscore.2.1.mpr ha
    omega

def missing (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 n).filter (fun y => 6 ∣ y ∨ 8 ∣ y)) \
    (((Finset.Icc 1 n).image (ArithmeticFunction.sigma 1)) ∩ Finset.Icc 1 n)).card

def flags (n bits : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun y => decide (6 ∣ y ∨ 8 ∣ y) && bits.testBit y

lemma missing_certificate (n bits k : ℕ) (hc : k ≤ (flags n bits).length)
    (hv : (entries n).all (fun y => !(bits.testBit y)) = true) :
    k ≤ missing n := by
  classical
  have hd : (flags n bits).Nodup := (List.nodup_range' (s := 1) (n := n) 1).filter _
  rw [← List.toFinset_card_of_nodup hd] at hc
  apply hc.trans (Finset.card_le_card _)
  intro y hy
  simp only [flags, List.mem_toFinset, List.mem_filter, range_mem, Bool.and_eq_true,
    decide_eq_true_eq] at hy
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hy.1, hy.2.1⟩, ?_⟩
  rintro hmem
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem).1
  have hxn := Finset.mem_Icc.mp hx
  have hmem : y ∈ entries n := by
    apply List.mem_map.mpr
    exact ⟨x, (range_mem ..).mpr hxn, (fastSigma_eq x).trans hx'⟩
  have := List.all_eq_true.mp hv y hmem
  simp [hy.2.2] at this
lemma gapMask_valid : (entries 32768).all (fun y => !(gapMask32768.testBit y)) = true := by
  obtain ⟨he, hg⟩ := entries_eq_assembled 64 (by decide)
  rw [show entries 32768 = assemble sigmaData 64 0 from he]
  exact hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma holes_32768 : 2683 ≤ missing 32768 := by
  apply missing_certificate (bits := gapMask32768)
  · decide +kernel
  · exact gapMask_valid


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma holes_16384 : 1260 ≤ missing 16384 := by
  apply missing_certificate (bits := gapMask32768)
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro y hy
    apply List.all_eq_true.mp gapMask_valid
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨x, (range_mem ..).mpr
      ⟨((range_mem ..).mp hx).1, le_trans ((range_mem ..).mp hx).2 (by decide)⟩, rfl⟩


end FiniteSigma

/- Encode sieved residue classes as bits, then certify upper bounds for their counts across the finite range. -/
namespace FiniteCore
open Finset A202277Images

def repBits (p count : ℕ) : ℕ :=
  ((1 <<< (p*count))-1) / ((1 <<< p)-1)

lemma repBits_eq (p c : ℕ) (hp : 0 < p) :
    repBits p c = ∑ i ∈ range c, (2:ℕ)^(p*i) := by
  have hpos : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  have h := geom_sum_mul_of_one_le hpos.le c
  rw [repBits]
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [← h, Nat.mul_div_cancel _ (by omega)]

lemma repBits_test {p c i : ℕ} (hp : 0 < p) :
    (repBits p c).testBit i = true ↔ p ∣ i ∧ i / p < c := by
  let s := (range c).image (p*·)
  have hs : repBits p c = ∑ j ∈ s, (2:ℕ)^j := by
    rw [repBits_eq _ _ hp, Finset.sum_image]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  rw [hs, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa [Nat.mul_div_cancel_left _ hp] using And.intro (dvd_mul_right p j) (mem_range.mp hj)
  · rintro ⟨hd,hl⟩
    exact mem_image.mpr ⟨i/p,mem_range.mpr hl,Nat.mul_div_cancel' hd⟩

def words (ps : List ℕ) (N : ℕ) : ℕ :=
  match ps with
  | [] => (1 <<< (N+1))-1
  | p::qs =>
    let w := words qs N
    w ^^^ (w &&& repBits p (N/p+1))

lemma words_test {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) (N i : ℕ) :
    (words ps N).testBit i = true ↔ i ≤ N ∧ ∀ p ∈ ps, ¬p ∣ i := by
  induction ps with
  | nil =>
    simp [words,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  | cons p ps ih =>
    have hp := hps p (by simp)
    specialize ih (fun q hq => hps q (by simp [hq]))
    simp only [words, Nat.testBit_xor, Nat.testBit_and]
    have hrep := repBits_test (p:=p) (c:=N/p+1) (i:=i) hp
    by_cases hi : i ≤ N
    · have hu := Nat.div_le_div_right (c:=p) hi
      simp only [hi,true_and] at ih ⊢
      simp only [List.mem_cons, forall_eq_or_imp]
      cases h₁ : (words ps N).testBit i <;> cases h₂ : (repBits p (N/p+1)).testBit i <;>
        simp_all
    · have hw : (words ps N).testBit i = false := by simpa [hi] using ih
      simp [hw,hi]

def exceptionBits : List ℕ → ℕ
  | [] => 0
  | p::ps => if p%24 = 19 then (1 <<< p) ||| exceptionBits ps else exceptionBits ps

lemma exception_test (ps : List ℕ) (i : ℕ) :
    (exceptionBits ps).testBit i = true ↔ i ∈ ps ∧ i%24=19 := by
  induction ps with
  | nil => simp [exceptionBits]
  | cons p ps ih =>
    by_cases h : p%24=19
    · simp [exceptionBits,h,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,ih]
      grind
    · simp [exceptionBits,h,ih]
      grind

def allBits (ps : List ℕ) (N : ℕ) :=
  words ps N ||| exceptionBits ps

def lane (ps : List ℕ) (N a x : ℕ) :=
  (((allBits ps N % (1 <<< (x+1))) >>> a) &&& repBits 24 (N/24+1))

lemma lane_test {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) {x N a i : ℕ} (hx : x ≤ N) :
    (lane ps N a x).testBit i = true ↔
      24 ∣ i ∧ i+a ≤ x ∧ ((∀ p ∈ ps, ¬p ∣ i+a) ∨ (i+a ∈ ps ∧ (i+a)%24=19)) := by
  simp only [lane, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, allBits,Nat.testBit_or,
    Bool.or_eq_true, words_test hps, exception_test, repBits_test (by decide : 0<24)]
  rw [Nat.add_comm a i]
  by_cases h : i + a < x+1
  · have h₁ : i ≤ N := by omega
    have h₂ := Nat.div_le_div_right (c:=24) h₁
    simp [h, show i+a ≤ N by omega, show i+a ≤ x by omega, show i/24 < N/24+1 by omega]
    tauto
  · simp [h,show ¬ i+a ≤ x by omega]

def laneCount (ps : List ℕ) (N a x : ℕ) := (lane ps N a x) % 16777215

lemma lane_mod_eq (b : ℕ) (hb : ∀ i, b.testBit i = true → 24 ∣ i)
    (hc : b.bitIndices.toFinset.card < 16777215) :
    b % 16777215 = b.bitIndices.toFinset.card := by
  have he : ∀ i ∈ b.bitIndices.toFinset, Nat.ModEq 16777215 (2^i) 1 := by
    intro i hi
    obtain ⟨j,rfl⟩ := hb i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    rw [pow_mul]
    simpa using (show Nat.ModEq 16777215 ((2^24)^j) (1^j) from
      (by decide : Nat.ModEq 16777215 (2^24) 1).pow j)
  have ht := Nat.ModEq.sum (s:=b.bitIndices.toFinset) he
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using ht


def laneSet (ps : List ℕ) (N a x : ℕ) : Finset ℕ :=
  (lane ps N a x).bitIndices.toFinset.image (fun i => i+a)

lemma laneSet_mem {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N a y : ℕ} (hx : x ≤ N) (ha : a < 24) :
    y ∈ laneSet ps N a x ↔
      y%24=a ∧ y ≤ x ∧ ((∀ p ∈ ps, ¬p ∣ y) ∨ (y ∈ ps ∧ y%24=19)) := by
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hi' := (lane_test hps hx).mp (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    obtain ⟨hd,hj,hh⟩ := hi'
    refine ⟨?_,hj,hh⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  · rintro ⟨hmod,hle,hok⟩
    have hdiv : 24 ∣ y-a := by omega
    have ha' : a ≤ y := by omega
    apply mem_image.mpr
    refine ⟨y-a,List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ?_),by omega⟩
    rw [lane_test hps hx, Nat.sub_add_cancel ha']
    exact ⟨hdiv,hle,hok⟩

lemma laneSet_card {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N a : ℕ} (hx : x ≤ N) (hN : N+1 < 16777215) :
    (laneSet ps N a x).card = laneCount ps N a x := by
  have hb : ∀ i, (lane ps N a x).testBit i = true → 24 ∣ i :=
    fun i hi => ((lane_test hps hx).mp hi).1
  have hs : (lane ps N a x).bitIndices.toFinset ⊆ range (N+1) := by
    intro i hi
    have h := ((lane_test hps hx).mp (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))).2.1
    exact mem_range.mpr (by omega)
  have hc := card_le_card hs
  rw [card_range] at hc
  rw [laneSet, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  exact (lane_mod_eq _ hb (lt_of_le_of_lt hc hN)).symm

def rankAt (ps : List ℕ) (N x : ℕ) :=
  laneCount ps N 1 x + laneCount ps N 13 x + laneCount ps N 19 x +
    if 3 ≤ x then 1 else 0

lemma cand_le_rank {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N : ℕ} (hx : x ≤ N) (hN : N+1 < 16777215) :
    (boundedCandidates ps.toFinset x).card ≤ rankAt ps N x := by
  let A := laneSet ps N 1 x
  let B := laneSet ps N 13 x
  let C := laneSet ps N 19 x
  let T : Finset ℕ := if 3≤x then {3} else ∅
  have hs : boundedCandidates ps.toFinset x ⊆ A ∪ B ∪ C ∪ T := by
    intro y hy
    obtain ⟨hc,hyx⟩ := mem_inter.mp hy
    have hl := (mem_Icc.mp hyx).2
    simp only [candidates,mem_union] at hc
    simp only [mem_union]
    simp only [A,B,C, laneSet_mem hps hx (by decide : 1<24),
      laneSet_mem hps hx (by decide : 13<24), laneSet_mem hps hx (by decide : 19<24)]
    rcases hc with h | h
    · obtain ⟨_,hres,hp⟩ := mem_filter.mp h
      have hp' : ∀ p ∈ ps, ¬p ∣ y := by simpa using hp
      tauto
    · rcases mem_insert.mp h with rfl | hp
      · right
        simp [T,hl]
      · obtain ⟨hmem,h19⟩ := mem_filter.mp hp
        have hp' := List.mem_toFinset.mp hmem
        tauto
  have h₁ := card_union_le (s:=A) (t:=B)
  have h₂ := card_union_le (s:=A ∪ B) (t:=C)
  have h₃ := card_union_le (s:=A ∪ B ∪ C) (t:=T)
  have h₄ := card_le_card hs
  have hT : T.card = if 3 ≤ x then 1 else 0 := by split <;> simp_all [T]
  have hA := laneSet_card (a:=1) hps hx hN
  have hB := laneSet_card (a:=13) hps hx hN
  have hC := laneSet_card (a:=19) hps hx hN
  change A.card = _ at hA
  change B.card = _ at hB
  change C.card = _ at hC
  unfold rankAt
  omega

lemma cand_mono (ps : List ℕ) : Monotone (fun x => (boundedCandidates ps.toFinset x).card) := by
  intro x y hxy
  apply card_le_card
  intro n hn
  obtain ⟨hc,hi⟩ := mem_inter.mp hn
  have hi' : n ∈ Icc 1 y := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hxy⟩
  refine mem_inter.mpr ⟨?_,hi'⟩
  rcases mem_union.mp hc with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hi',(mem_filter.mp h).2⟩)
  · exact mem_union_right _ h
def grade (x v : ℕ) : Prop := 1000*v ≤ 43*x+230000 ∧ 1000*v ≤ 46*x+80000
instance gradeDec (x v : ℕ) : Decidable (grade x v) := by unfold grade; infer_instance

def gridOK (ps : List ℕ) (N : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (N < lo)
  | lo, u::us =>
    decide (u ≤ N ∧ grade lo (rankAt ps N u)) && gridOK ps N (u+1) us

lemma grid_sound {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) {N : ℕ} (hN : N+1 < 16777215)
    (lo : ℕ) (us : List ℕ) (hc : gridOK ps N lo us = true)
    (x : ℕ) (hlo : lo ≤ x) (hx : x ≤ N) : grade x (boundedCandidates ps.toFinset x).card := by
  induction us generalizing lo with
  | nil =>
    simp only [gridOK, decide_eq_true_eq] at hc
    omega
  | cons u us ih =>
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hu : x ≤ u
    · have hm := cand_mono ps hu
      change (boundedCandidates ps.toFinset x).card ≤ (boundedCandidates ps.toFinset u).card at hm
      have hr := cand_le_rank hps hc.1.1 hN
      have hg := hc.1.2
      unfold grade at *
      omega
    · exact ih (u+1) hc.2 (by omega)

def primes : List ℕ := [5, 7, 11, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 67, 71, 79, 83, 89, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179, 191, 197, 199, 211, 223, 227, 233, 239, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 317, 331, 347, 353, 359, 367, 379, 383, 389, 401, 419, 431, 439, 443, 449, 461, 463, 467, 479, 487, 491, 499]

lemma primes_pos : ∀ p ∈ primes, 0 < p := by decide +kernel

def cutoffs : List ℕ := [1260, 2352, 3312, 4200, 5112, 5940, 6708, 7500, 8268, 8970, 9660, 10320, 10986, 11700, 12432, 13032, 13668, 14340, 14988, 15642, 16338, 17010, 17592, 18186, 18720, 19356, 19992, 20610, 21282, 21996, 22716, 23472, 24180, 24960, 25800, 26640, 27540, 28572, 29640, 30696, 31848, 33012, 34266, 35616, 36978, 38370, 39882, 41442, 43002, 44628, 46380, 48252, 50220, 52386, 54576, 56820, 59076, 61356, 63600, 65826, 67992, 70488, 72906, 75282, 77892, 80712, 83442, 86388, 89328, 92412, 95592, 98778, 102000, 105396, 108768, 112596, 116730, 120828, 125106, 129732, 134586, 139626, 144972, 150570, 156420, 162996, 169932, 177480, 185652, 193956, 202746, 212226, 222420, 233172, 244956, 257616, 271026, 285960, 301932, 318882, 336900, 356100, 376698, 399096, 423066, 448176, 474906, 503316, 533016, 564840, 598122, 633468, 670626, 709908, 751362, 795642, 841410, 889872, 940770, 994122, 1049940, 1108500, 1169928, 1234116, 1301172, 1371948, 1445796, 1522428, 1602948, 1686372, 1773810, 1865466, 1961106, 2060196, 2163252, 2271132, 2383572, 2500680, 2622156, 2748432, 2879796, 3016680, 3159396, 3307218, 3460692, 3620802, 3786858, 3959652, 4138920, 4324992, 4517328, 4717836, 4925442, 5140356, 5363796, 5594850, 5834556, 6083586, 6341808, 6609816, 6887916, 7175106, 7472826, 7780626, 8099796, 8431332, 8773968, 9128610, 9495090, 9874338, 10267560, 10674360, 11096130, 11532426, 11982876, 12449298, 12933000, 13434036, 13952010, 14486976, 15040740, 15614436, 16000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma medium_grid : gridOK primes 16000000 0 cutoffs = true := by decide +kernel

lemma medium (x : ℕ) (hx : x ≤ 16000000) : grade x (boundedCandidates primes.toFinset x).card :=
  grid_sound primes_pos (by decide) 0 cutoffs medium_grid x (Nat.zero_le x) hx

end FiniteCore

namespace A202277Bridge

def smallBlock : ℕ → ℕ
  | 0 => 368057469452668826729898681387262870844333280284335659944770355455346991681655957742168209939280077333796091020592081497010291180966359846995016164638976
  | 1 => 578376028350464972922801078353977676087345192251638370871315069227646759741137399774902673666271308477336609271014511443930510914014146694719579628177159
  | 2 => 841274223055221778796801568344982643407969101759080676140370539420228000998696470036375950260470616327639077896504384270934982769903915026605241105320715
  | 3 => 1051592778819027223496001960643595774664707462061062277945599194543808630269998513342770799062030271793129472980052248290448734088904314846466616176218384
  | 4 => 1261911334582832667465513280538291302050623900495252268060883347224819940725571263418753100568110775759635523372820324913360609720727285362805417109099540
  | 5 => 1524809529287541653166164913960755840635627439452489630844128682188936407794165457771976253897789631211943125513857992814484728743630296051935833983817752
  | 6 => 1735128085051394918768403235061933028222479052914792136417780758341388757293355810199336939752885713447741846203023885427038061758615387130534895558663453
  | 7 => 1892867001874249002292803529158469802091326977618538077187216389031151673246804251407072302506607116936814456780224453040981553260984796325439520431481121
  | 8 => 2103185557638006626088965992484627493078414718697309429989990873354166728150586079364644057064368018723842514367364638755327411595149460074202180165575716
  | 9 => 2313504113401859891691204313415910704349380769043393226603611092857893857473092833348165652225445498003368108217647481722110321648875889997545870092478760
  | 10 => 2523822669165665336390404705544627266913885369175827177315383986382764098191441756197748740067402572357520371108925142841365813850891416691206793917639724
  | 11 => 2734141224929470781089605097503455037875644276430947976527017694930734895366307516003618617222614991835734960264425719495788426030058446433267333762920496
  | 12 => 2997039416500236885469903582996252307604993245106373577145468677754231369141256954685248573719159099222121780015309264227442181527982276620459848121005364
  | 13 => 3207357975398033031662805979962964520471656960020347064874726988502346262090251232456154372098687149584454334212393845070339004825756562384837316431132985
  | 14 => 3365096892220887115187206273889612502698202667988237076653040928826677708395555870476477671742117917960689550803251233363374820949347112998716075935612221
  | 15 => 3522835805909750497217904563318050194917568714203028412183931638602548739091024171271508419701426737350688503268515545521312171560119808538162933864087616
  | 16 => 3680574725866595282236006862252585211464923950741643113168139089539741182385721377838256934186127954506030401582759948435206788370499846176274480797795139
  | 17 => 3890893281630400726935207254381304366405776747936616117454889153545940326673256700003228706106681819231500835287938858956797359676469106155963776091178566
  | 18 => 4101211834260215470140705641672027871004913906463876753968085269508692735480553277644890361408726830839535825656540944753595355735739091765017828521626442
  | 19 => 4258950754217060255158807940606562887552269143002491454952292720445385905251522844387181892770911465098128201148013989281639184065069398656146271319772750
  | 20 => 4416689671039914338683208234703102253757908740901023700895028818005617355078764001939521708645810178698977933249248229442458455473911906905779218121052497
  | 21 => 4521848948921817061032808430767461831228335139493905217585201114352723105246290724017919261909123536110716721722188774100649937180942094043781578343339092
  | 22 => 4732167504685622505732008822896178393792839739617129056851132015435409622373125202366955763283598879276878297292104131966140161376507704371618509395220054
  | 23 => 4889906421508428768353371188190156296044714281408669622222731094990454945941044440134194294196346760115521062924826558992797985671898878539774449162017370
  | 24 => 5047645335197339971287107406251264068278308017667563152562013369146971750211328845254946995791750631057241393604554318016511051465597879197056913620426077
  | 25 => 5257963894095136116750320730983957838303175244078079125403231200142050900295267477215465772369992873446826337229756658458834079559914666479568160160768096
  | 26 => 5468282449858893741276172266544133972132059473669517964006884725896099661188652771581585057388610447634281882696521922106857797870734030609077072344409188
  | 27 => 5731180641429707666559508680669601321796523084653540262632518229333691499920866831687471158440775455625209271199699868731532645626555632210803069223987304
  | 28 => 5783760283504649729228010783539776760873451922608483417841536309056447228659177127247867344307291674689817664315739080760442851409074972438200856945192301
  | 29 => 5941499200327503812752411077636316127079091520497805692873578208394350334895336503445536453697490538544994509706167986800738262734093454000886877007015534
  | 30 => 5994078839268455173927211175668495915814304719794246451217592174840318036974056295511426156827556826496720124836311410969913421012361981655776517801734513
  | 31 => 6309556672914163340246322691627553613007439229997684321370671967383406978744883005583375774206860773489694949905075213702101237880300182665807024610243186
  | 32 => 6467295589737017424500412057958114014431223513462213276311573509398357728530526511231851225151878127155418465903625500201057717977479115230200683250088056
  | 33 => 6677614145500822869199612450086833169332519786780223420755093604262852026216627658041564241255687706929815224392925136505837295172670627052387503215246459
  | 34 => 6887932701264628313898812842215552324312929107824529372152991042743771009187628693857528825120171519561291457288471683301606500951721689786650573112573823
  | 35 => 7150830895969385119772813332206557291633553017331971677422046512936352258063380899220509231434942452195571350934877239338794023667940587609259439353463683
  | 36 => 7308569812792239203297213626472990634155078178337512380350257770849779417170687145281259393319024593913604895450935445944372705446863764287186978652850312
  | 37 => 7466308729615093286821613920569530000400274300094587684849983235327413695178210473356337844469412889145035881247301421608180357709722481731662993609689995
  | 38 => 7624047646437947370346014214666069366605913897983909959879880771209647174262361936681424694013336462093381998766773316353146288259294113421657703948652174
  | 39 => 7834366199067762113551512601956792871244607580378923344794753590783259960383477824747101261685257590780878372010861058146536991177090608625163582657630609
  | 40 => 7939525480083655536665125730625127063799048408196557800947943488886403706309860626399978856157427902107951676466766603056028340349041919095767047928649109
  | 41 => 8097264396906461800016177167983229432537277351507584423845874487934899160015830084730847305261506541806149048599215959254947854113078192227135563576612759
  | 42 => 8412742227418227086474313680310770547331952772639771686578907221688904683249395537471887996115986758249860138420046767121311317399436759180507855573457818
  | 43 => 8517901508434120510317615881213123182728190088960863657620137599545084172040950231111014388648371611801124053895422376564639532771712932320491989853315232
  | 44 => 8675640425256974593842016175309665141310177883912725126760160100129001215836757777999218756614662221127894301369634625783691958439656014500203474721088162
  | 45 => 8728220064197925955016816273341844930045391083209165885106318430030139271543874089289095512314432873966586555624912013435523081445876399136755988983817637
  | 46 => 8938538619961731398986327593236543049768099194828932209484208851359790045805536675651883215215697994098357239633924278673874973504068917943087225211627174
  | 47 => 9201436814666440384686979226659004995976754536732840349068023419844551291753556567796659556607709662917909196831978023737353396982810695484378724153600682
  | 48 => 9359175728355351587620715444890006744526233836107952588369481914104963669828921090585265467138784699992231782714397708834122685254731844867786992843206575
  | 49 => 9569494287253147733813617841856718957432454074889678824500416928464438213615229826252946674577772955773991608253858675456130675332300127837643111283208882
  | 50 => 9779812843016905357609780305012982672064099728993688690854321414205865634153172812116659645318196839632864700946321953536207707574160086214333590700209846
  | 51 => 9937551759839807262037218528081980070915738143159550297550956093148164521106676748575744549822338991499885651958089573562755819723716032904134752967768762
  | 52 => 10095290676662661345561618822178519437160934264907415631137842995947800835989419763700938940208269427739672947826912453422477384596219377607154769195810237
  | 53 => 10147870315603612706736418920210699225896147464213066360392551160616096881659221337121499349823035565437069982434844569267341220129042525564140454760464576
  | 54 => 10358188868233427449941917307501422730534841146608079745307423980189709660162027843909807011928445714181528521749005655805644942304839461803291417736561345
  | 55 => 10568507427131223596134819704468134943401504861531263203949520852615822516235686188454735094813490285848421985654120339755202346147859362653539264251676101
  | 56 => 10831405621835932581105782265656578446768363714922503857734600743125219675727568653434453707919522598667377003549183604583560953284900993661112696114366921
  | 57 => 11041724174465795145214318581919759984053056213594056714844925409612243649404599206439945096356576594614623621328007580442838775383709455740286640583528142
  | 58 => 11252042733363591290677531906652453754117479963872325576620823374982368937269323772726891929197549699943546462066068069428747580111137838926209085598782162
  | 59 => 11304622372304542652582021076918654578070837848734763043963002785883055946924755294166286172964251909621007252980762407142239815860085748684642086288807638
  | 60 => 11462361289127396736106421371015193944236920922756332430060364550845413641856517342388932018815155286234801268770770792760515746004939456319099632260470743
  | 61 => 11567520567009299458456021567079553521746903845216966835683072618112894457318354254495734688201593970287254204325917268643746752547973137206534476576512730
  | 62 => 11725259483832105721077383932203634855266988102961996749582838172706670603447495737277236821236080410475216492579088655368316551815134322918523492131200220
  | 63 => 11988157675402919646360720346498996181326450324797743394504860370778394911545696628206178679904817357082209189329468515603901373941054201026910192362643679
  | _ => 0

def smallC (x : ℕ) : ℕ := ((smallBlock (x/64)) >>> (8*(x%64))) % 256

end A202277Bridge

namespace FiniteCore
open Finset A202277Images

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma small_table_ok : (List.range 4096).all (fun i =>
    decide (rankAt primes 4095 i ≤ A202277Bridge.smallC i)) = true := by
  decide +kernel

lemma small_bound (x : ℕ) (hx : x ≤ 4095) :
    (boundedCandidates primes.toFinset x).card ≤ A202277Bridge.smallC x := by
  have h := List.all_eq_true.mp small_table_ok x (List.mem_range.mpr (by omega))
  exact (cand_le_rank primes_pos hx (by decide)).trans (of_decide_eq_true h)

end FiniteCore

namespace RoughEstimate
open Finset

def ok (n : ℕ) : Prop := n % 24 = 1 ∨ n % 24 = 13 ∨ n % 24 = 19

instance okDec (n : ℕ) : Decidable (ok n) := by unfold ok; infer_instance

/- Count points in three residue classes after excluding divisibility by the primes already processed. Multiplication by u keeps track of the class change at the next prime. -/
def sift (ps : List ℕ) (u x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => ok (u*n) ∧ ps.all (fun q => decide (¬ q ∣ n))

def cnt (ps : List ℕ) (u x : ℕ) := (sift ps u x).card

lemma mem_sift {ps u x n} : n ∈ sift ps u x ↔
    (1 ≤ n ∧ n ≤ x) ∧ ok (u*n) ∧ ∀ p ∈ ps, ¬p ∣ n := by
  simp [sift, List.all_eq_true]

lemma ok_mod (a b : ℕ) (h : a % 24 = b % 24) : ok a ↔ ok b := by
  simp only [ok,h]

lemma cnt_step (ps : List ℕ) (p u x : ℕ) (hp : 0 < p)
    (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    cnt (p::ps) u x + cnt ps (u*p%24) (x/p) = cnt ps u x := by
  have hrem : (sift ps u x).filter (fun n => p ∣ n) =
      (sift ps (u*p%24) (x/p)).image (p*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,⟨k,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_sift.mp hn
      apply mem_image.mpr
      refine ⟨k,mem_sift.mpr ⟨⟨by by_contra! hz; simp_all,
        (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h2)⟩,?_,?_⟩,rfl⟩
      · apply (ok_mod _ _ ?_).mp h3
        rw [← Nat.mul_assoc, Nat.mod_mul_mod]
      · exact fun q hq hd => h4 q hq (dvd_mul_of_dvd_right hd _)
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_sift.mp hk
      refine mem_filter.mpr ⟨mem_sift.mpr ⟨⟨Nat.mul_pos hp h1,?_⟩,?_,?_⟩,dvd_mul_right _ _⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp h2
      · apply (ok_mod _ _ ?_).mp h3
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
      · exact fun q hq hd => h4 q hq ((hc q hq).dvd_of_dvd_mul_left hd)
  have hkeep : (sift ps u x).filter (fun n => ¬p ∣ n) = sift (p::ps) u x := by
    ext n
    simp only [mem_sift,mem_filter,List.mem_cons,forall_eq_or_imp]
    tauto
  have h := card_filter_add_card_filter_not (s := sift ps u x) (p := fun n => p ∣ n)
  rw [hrem,hkeep,card_image_of_injective _ (fun a b hh => Nat.eq_of_mul_eq_mul_left hp hh)] at h
  exact (Nat.add_comm _ _).trans h

end RoughEstimate

namespace RoughEstimate
open Finset

/- For the initial sieve by 5 and 7, the class pattern repeats every 840 integers. -/
def seedTest (u k : ℕ) : Bool :=
  decide (ok (u*(k+1)) ∧ ¬7 ∣ (k+1) ∧ ¬5 ∣ (k+1))

def seedCount (u x : ℕ) : ℕ := Nat.count (fun k => seedTest u k = true) x

lemma seed_eq (u x : ℕ) : cnt [7,5] u x = seedCount u x := by
  unfold cnt seedCount
  rw [Nat.count_eq_card_filter_range]
  have hi : sift [7,5] u x =
      ((range x).filter fun k => seedTest u k = true).image (·+1) := by
    ext n
    simp only [mem_sift, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,forall_eq,
      mem_image,mem_filter,mem_range,seedTest,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1,h2⟩, h3,h4,h5⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      exact ⟨k,⟨by omega,h3,h4,h5⟩,rfl⟩
    · rintro ⟨k,⟨hk,h₁,h₂,h₃⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,h₁,h₂,h₃⟩
  rw [hi,card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)]

lemma seedTest_period (u k : ℕ) : seedTest u (840+k) = seedTest u k := by
  have h : (u*(840+k+1))%24 = (u*(k+1))%24 := by
    rw [show 840+k+1 = 840+(k+1) by omega, Nat.mul_add]
    omega
  have h₇ : 7 ∣ (840+k+1) ↔ 7 ∣ (k+1) := by omega
  have h₅ : 5 ∣ (840+k+1) ↔ 5 ∣ (k+1) := by omega
  unfold seedTest
  apply decide_eq_decide.mpr
  simp only [ok,h,h₇,h₅]

lemma seed_period (u x : ℕ) : seedCount u (840+x) = seedCount u 840 + seedCount u x := by
  unfold seedCount
  rw [Nat.count_add]
  simp only [seedTest_period]

def checkSeed (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,v => decide (35*v ≤ 3*n+61 ∧ 3*(n+1) ≤ 35*v+61 ∧ v=72)
  | k+1,n,v => decide (35*v ≤ 3*n+61 ∧ 3*(n+1) ≤ 35*v+61) &&
      checkSeed u k (n+1) (if seedTest u n then v+1 else v)

lemma checkSeed_sound (u k n : ℕ) (h : checkSeed u k n (seedCount u n) = true) :
    (∀ x, n ≤ x → x ≤ n+k → 35*seedCount u x ≤ 3*x+61 ∧ 3*(x+1) ≤ 35*seedCount u x+61) ∧
    seedCount u (n+k) = 72 := by
  induction k generalizing n with
  | zero =>
    simp only [checkSeed,decide_eq_true_eq] at h
    constructor
    · intro x hl hu
      have he : n=x := by omega
      subst x
      exact ⟨h.1,h.2.1⟩
    · simpa using h.2.2
  | succ k ih =>
    simp only [checkSeed,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs : seedCount u (n+1) = (if seedTest u n then seedCount u n+1 else seedCount u n) := by
      simp only [seedCount,Nat.count_succ]
      split <;> simp_all
    have hr := ih (n+1) (hs ▸ h.2)
    constructor
    · intro x hl hu
      rcases eq_or_lt_of_le hl with rfl|hlt
      · exact h.1
      · exact hr.1 x hlt (by omega)
    · simpa only [show n+(k+1)=(n+1)+k by omega] using hr.2

def units : List ℕ := [1,5,7,11,13,17,19,23]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checked_seeds : ∀ u ∈ units, checkSeed u 840 0 0 = true := by decide +kernel

lemma seed_bounds (u : ℕ) (hu : u ∈ units) (x : ℕ) :
    35*cnt [7,5] u x ≤ 3*x+61 ∧ 3*(x+1) ≤ 35*cnt [7,5] u x+61 := by
  have hs := checkSeed_sound u 840 0 (checked_seeds u hu)
  rw [seed_eq]
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ 840
    · exact hs.1 x (by omega) hx
    · let y := x-840
      have hy : y<x := by dsimp [y]; omega
      have hrec := ih y hy
      have he : x=840+y := by dsimp [y]; omega
      rw [he,seed_period,show seedCount u 840=72 from hs.2]
      omega

end RoughEstimate

namespace RoughEstimate

/- An affine lower bound and upper bound valid at every nonnegative rational cutoff. Slopes and intercepts use the common scale 350000000. -/
structure Band where
  la : ℤ
  lb : ℤ
  ua : ℤ
  ub : ℤ
  deriving Inhabited, DecidableEq

def Holds (ps : List ℕ) (b : Band) : Prop :=
  ∀ u ∈ units, ∀ t : ℚ, 0 ≤ t →
    b.la*t+b.lb ≤ 350000000*(cnt ps u ⌊t⌋₊ : ℚ) ∧
    350000000*(cnt ps u ⌊t⌋₊ : ℚ) ≤ b.ua*t+b.ub

def clipLow (j : ℕ) (b : Band) : Band :=
  if b.la * 2^j + b.lb < 0 then ⟨0,0,b.ua,b.ub⟩ else b

lemma clip_holds {ps b} (h : Holds ps b) (j : ℕ) : Holds ps (clipLow j b) := by
  intro u hu t ht
  have hh := h u hu t ht
  unfold clipLow
  split
  · exact ⟨by simp,hh.2⟩
  · exact hh

def initialBand (j : ℕ) : Band := clipLow j ⟨30000000,-610000000,30000000,610000000⟩

lemma initial_holds (j : ℕ) : Holds [7,5] (initialBand j) := by
  apply clip_holds
  intro u hu t ht
  obtain ⟨hl,hh⟩ := seed_bounds u hu ⌊t⌋₊
  have hl' : (35:ℚ)*cnt [7,5] u ⌊t⌋₊ ≤ 3*(⌊t⌋₊:ℕ)+61 := by exact_mod_cast hl
  have hh' : (3:ℚ)*((⌊t⌋₊:ℕ)+1) ≤ 35*cnt [7,5] u ⌊t⌋₊+61 := by exact_mod_cast hh
  norm_num
  constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]

/- Subtract the previous survivor count at the cutoff divided by p. Rounding the coefficient of a subtracted lower bound downward preserves the resulting upper bound. -/
def combine (p j : ℕ) (a b : Band) : Band :=
  clipLow j ⟨a.la+((-b.ua)/(p:ℤ)),a.lb-b.ub,a.ua-b.la/(p:ℤ),a.ub-b.lb⟩

lemma div_round_le (a : ℤ) {p : ℕ} (hp : 0<p) :
    (((a/(p:ℤ)):ℤ):ℚ) ≤ (a:ℚ)/p := by
  apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℚ)<p)).mpr
  exact_mod_cast Int.ediv_mul_le a (by exact_mod_cast hp.ne' : (p:ℤ)≠0)

lemma combine_holds {ps : List ℕ} {p : ℕ} (hp : 0<p)
    (hc : ∀ q ∈ ps, q.Coprime p) (hu' : ∀ u ∈ units, u*p%24 ∈ units)
    {a b} (ha : Holds ps a) (hb : Holds ps b) (j : ℕ) : Holds (p::ps) (combine p j a b) := by
  apply clip_holds
  intro u hu t ht
  have h₁ := ha u hu t ht
  have h₂ := hb _ (hu' _ hu) (t/p) (by positivity)
  rw [Nat.floor_div_natCast] at h₂
  have hstep : (cnt (p::ps) u ⌊t⌋₊ : ℚ)+cnt ps (u*p%24) (⌊t⌋₊/p)=cnt ps u ⌊t⌋₊ := by
    exact_mod_cast cnt_step ps p u ⌊t⌋₊ hp hc
  have hL := mul_le_mul_of_nonneg_right (div_round_le (-b.ua) hp) ht
  have hU := mul_le_mul_of_nonneg_right (div_round_le b.la hp) ht
  dsimp only
  push_cast at hL ⊢
  rw [div_mul_eq_mul_div, neg_mul, neg_div] at hL
  rw [div_mul_eq_mul_div] at hU
  simp only [mul_div_assoc'] at h₂
  constructor <;> linarith

end RoughEstimate

namespace RoughEstimate

abbrev BandRow := Fin 31 → Band

def bandStep (r : BandRow) (p : ℕ) : BandRow := fun j =>
  let i := j.val - ((p*p).log2 + 1)/2
  combine p j (r j) (r ⟨i, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)

def eligible (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | p::qs => decide (0<p ∧ (∀ q ∈ ps, q.Coprime p) ∧ ∀ u ∈ units, u*p%24∈units) &&
      eligible (p::ps) qs

def rowTrue (ps : List ℕ) (r : BandRow) : Prop := ∀ j, Holds ps (r j)

lemma advance_row (ps qs : List ℕ) (r : BandRow) (h : rowTrue ps r)
    (he : eligible ps qs = true) :
    rowTrue (qs.reverse++ps) (qs.foldl bandStep r) := by
  induction qs generalizing ps r with
  | nil => simpa using h
  | cons p qs ih =>
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
    have step : rowTrue (p::ps) (bandStep r p) := by
      intro j
      exact combine_holds he.1.1 he.1.2.1 he.1.2.2 (h _) (h _) _
    simpa using ih (p::ps) (bandStep r p) step he.2

def readBand (d : List Band) : BandRow := fun j => d[j.val]?.getD default

abbrev BandStage := List ℕ × List Band

def finalPs (ps : List ℕ) : List BandStage → List ℕ
  | [] => ps
  | (qs,_)::ts => finalPs (qs.reverse++ps) ts

def finalBands (r : BandRow) : List BandStage → BandRow
  | [] => r
  | (_,d)::ts => finalBands (readBand d) ts

/- At each checkpoint, verify the new affine coefficients and all coprimality and residue-class conditions needed to propagate them. -/
def checkBands (ps : List ℕ) (r : BandRow) : List BandStage → Bool
  | [] => true
  | (qs,d)::ts =>
    eligible ps qs && decide (∀ j : Fin 31, qs.foldl bandStep r j = readBand d j) &&
      checkBands (qs.reverse++ps) (readBand d) ts

lemma checkBands_sound (ps : List ℕ) (r : BandRow) (ts : List BandStage)
    (h : rowTrue ps r) (hc : checkBands ps r ts = true) :
    rowTrue (finalPs ps ts) (finalBands r ts) := by
  induction ts generalizing ps r with
  | nil => exact h
  | cons st ts ih =>
    obtain ⟨qs,d⟩ := st
    simp only [checkBands,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hh := advance_row ps qs r h hc.1.1
    exact ih _ _ (fun j => hc.1.2 j ▸ hh j) hc.2

def tBand (la lb ua ub : ℤ) : Band := ⟨la,610000000*lb,ua,610000000*ub⟩

def bandStage0 : BandStage :=
  ([11, 17, 19, 23, 29],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 21590242 (-6) 27272728 2, tBand 21590242 (-6) 27272728 2, tBand 21590242 (-6) 25668450 4, tBand 21590242 (-6) 24325923 7, tBand 21894210 (-8) 23285529 11, tBand 22106831 (-10) 22505367 16, tBand 22191266 (-12) 22505367 16, tBand 22316337 (-16) 22505367 16, tBand 22421002 (-22) 22496924 17, tBand 22456877 (-26) 22473226 21, tBand 22456877 (-26) 22469137 22, tBand 22456877 (-26) 22462554 26, tBand 22456877 (-26) 22460149 28, tBand 22457535 (-28) 22458136 31, tBand 22457991 (-30) 22458136 31, tBand 22457991 (-30) 22458136 31, tBand 22458118 (-32) 22458136 31, tBand 22458118 (-32) 22458136 31] ++
    List.replicate 5 (tBand 22458118 (-32) 22458124 32))

def bandStage1 : BandStage :=
  ([31, 41, 43, 47, 53],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 17988781 (-11) 27272728 2, tBand 17988781 (-11) 25668450 4, tBand 17988781 (-11) 24325923 7, tBand 18292749 (-13) 23285529 11, tBand 18723290 (-18) 20843345 37, tBand 18917210 (-22) 20843345 37, tBand 19170470 (-32) 20084891 56, tBand 19446809 (-51) 20076448 57, tBand 19619713 (-73) 20028462 67, tBand 19768698 (-115) 19989441 81, tBand 19866738 (-167) 19958828 101, tBand 19866738 (-167) 19938570 126, tBand 19875775 (-181) 19915200 176, tBand 19879104 (-203) 19900993 232, tBand 19881855 (-233) 19893640 288, tBand 19883883 (-275) 19888919 360, tBand 19885076 (-320) 19887938 386, tBand 19886150 (-392) 19887856 396, tBand 19886875 (-478) 19887709 426, tBand 19887178 (-546) 19887574 472, tBand 19887307 (-604) 19887496 522, tBand 19887350 (-638) 19887445 582])

def bandStage2 : BandStage :=
  ([59, 67, 71, 79, 83],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 15868815 (-16) 25668450 4, tBand 15868815 (-16) 24325923 7, tBand 16172783 (-18) 23285529 11, tBand 16603324 (-23) 20843345 37, tBand 16989968 (-32) 20843345 37, tBand 17243228 (-42) 19279203 92, tBand 17632933 (-71) 18864962 122, tBand 17900708 (-108) 18816976 132, tBand 18123213 (-170) 18756476 156, tBand 18393831 (-352) 18695439 201, tBand 18393831 (-352) 18656049 256, tBand 18488891 (-567) 18614783 356, tBand 18495350 (-608) 18577856 527, tBand 18501490 (-688) 18555613 723, tBand 18506880 (-820) 18538293 1045, tBand 18511094 (-1015) 18525525 1591, tBand 18514061 (-1262) 18525443 1601, tBand 18516942 (-1698) 18522652 2006, tBand 18518843 (-2256) 18522264 2172, tBand 18519874 (-2844) 18521897 2472, tBand 18520576 (-3698) 18521617 2902])

def bandStage3 : BandStage :=
  ([89, 101, 103, 107, 113],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 14397582 (-21) 25668450 4, tBand 14397582 (-21) 24325923 7, tBand 14701550 (-23) 23285529 11, tBand 15132091 (-28) 20843345 37, tBand 15549378 (-38) 20843345 37, tBand 15905742 (-52) 19279203 92, tBand 16313473 (-83) 18686661 138, tBand 16656982 (-131) 18067568 222, tBand 16941931 (-209) 18003653 248, tBand 17279323 (-433) 17926286 306, tBand 17371650 (-537) 17866277 390, tBand 17484284 (-807) 17806388 540, tBand 17554530 (-1098) 17754047 786, tBand 17583611 (-1372) 17713382 1143, tBand 17599712 (-1674) 17682008 1699, tBand 17607028 (-2018) 17656626 2709, tBand 17613091 (-2532) 17644720 3575, tBand 17618320 (-3354) 17639552 4351, tBand 17622527 (-4583) 17634834 5638, tBand 17625514 (-6231) 17633140 6632, tBand 17627583 (-8525) 17632229 7830])

def bandStage4 : BandStage :=
  ([127, 131, 137, 139, 149],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 13296203 (-26) 24325923 7, tBand 13600171 (-28) 23285529 11, tBand 14030712 (-33) 20843345 37, tBand 14447999 (-43) 20843345 37, tBand 14904489 (-62) 19279203 92, tBand 15312220 (-93) 18686661 138, tBand 15714626 (-151) 17744405 288, tBand 16048862 (-244) 17491246 363, tBand 16424450 (-488) 17402719 431, tBand 16606435 (-722) 17326904 540, tBand 16719069 (-992) 17251695 740, tBand 16846739 (-1558) 17184802 1066, tBand 16897574 (-2062) 17129167 1578, tBand 16943380 (-2980) 17084319 2394, tBand 16953704 (-3478) 17047751 3824, tBand 16962771 (-4302) 17022899 5850, tBand 16970435 (-5594) 17013026 7406, tBand 16977066 (-7673) 17004173 10043, tBand 16982176 (-10701) 16999058 13042, tBand 16985958 (-15090) 16996760 16070])

def bandStage5 : BandStage :=
  ([151, 163, 167, 173, 179],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 12392827 (-31) 24325923 7, tBand 12696795 (-33) 23285529 11, tBand 13127336 (-38) 20843345 37, tBand 13544623 (-48) 20843345 37, tBand 14083238 (-72) 19279203 92, tBand 14490969 (-103) 18686661 138, tBand 14941683 (-171) 17744405 288, tBand 15316346 (-279) 17101740 503, tBand 15723263 (-543) 17004058 581, tBand 15978788 (-907) 16915279 715, tBand 16091422 (-1177) 16827504 965, tBand 16266192 (-2018) 16745877 1396, tBand 16334870 (-2752) 16677965 2063, tBand 16409051 (-4420) 16620418 3189, tBand 16431749 (-5563) 16573299 5114, tBand 16443593 (-6747) 16536759 8400, tBand 16453697 (-8634) 16520521 11386, tBand 16462743 (-11813) 16508277 15373, tBand 16470039 (-16671) 16498752 21752, tBand 16475644 (-23930) 16494707 27760])

def bandStage6 : BandStage :=
  ([191, 197, 199, 211, 223],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 11656008 (-36) 24325923 7, tBand 11959976 (-38) 23285529 11, tBand 12390517 (-43) 20843345 37, tBand 12807804 (-53) 20843345 37, tBand 13346419 (-77) 19279203 92, tBand 13821134 (-113) 18686661 138, tBand 14271848 (-181) 17744405 288, tBand 14685913 (-299) 17101740 503, tBand 15125805 (-578) 16706920 746, tBand 15406882 (-962) 16610675 890, tBand 15579497 (-1362) 16512326 1165, tBand 15754267 (-2203) 16420450 1646, tBand 15861361 (-3212) 16339309 2433, tBand 15950095 (-5110) 16271091 3724, tBand 15995935 (-7003) 16212902 5989, tBand 16023564 (-9262) 16166773 9835, tBand 16039018 (-11859) 16140218 14171, tBand 16050319 (-15728) 16121447 20018, tBand 16059873 (-21886) 16108566 28007, tBand 16067585 (-31400) 16100229 38220])

def bandStage7 : BandStage :=
  ([227, 233, 239, 251, 257],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 11337283 (-43) 23285529 11, tBand 11767824 (-48) 20843345 37, tBand 12185111 (-58) 20843345 37, tBand 12723726 (-82) 19279203 92, tBand 13255049 (-123) 18686661 138, tBand 13705763 (-191) 17744405 288, tBand 14153127 (-319) 17101740 503, tBand 14620884 (-613) 16558436 857, tBand 14923557 (-1017) 16367598 1090, tBand 15146863 (-1547) 16260314 1390, tBand 15321633 (-2388) 16159776 1921, tBand 15461192 (-3672) 16067456 2828, tBand 15562226 (-5800) 15988915 4309, tBand 15627623 (-8443) 15921371 6914, tBand 15668591 (-11777) 15866370 11370, tBand 15694053 (-15920) 15830455 17131, tBand 15707579 (-20568) 15805671 24938, tBand 15719248 (-28151) 15788785 35187, tBand 15728939 (-40170) 15776821 49605])

def bandStage8 : BandStage :=
  ([263, 269, 271, 281, 283],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 10788217 (-48) 23285529 11, tBand 11218758 (-53) 20843345 37, tBand 11636045 (-63) 20843345 37, tBand 12174660 (-87) 19279203 92, tBand 12755899 (-133) 18686661 138, tBand 13206613 (-201) 17744405 288, tBand 13683339 (-339) 17101740 503, tBand 14175666 (-648) 16558436 857, tBand 14497380 (-1072) 16164124 1315, tBand 14765384 (-1732) 16048960 1640, tBand 14940154 (-2573) 15940784 2221, tBand 15108341 (-4132) 15838606 3248, tBand 15220219 (-6490) 15749976 4944, tBand 15302860 (-9883) 15674182 7889, tBand 15355590 (-14292) 15610778 13005, tBand 15390997 (-20205) 15566124 20266, tBand 15409519 (-26458) 15535661 30133, tBand 15423210 (-35591) 15514361 43292, tBand 15434796 (-50365) 15499197 61915])

def bandStage9 : BandStage :=
  ([293, 307, 311, 317, 331],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 10306370 (-53) 23285529 11, tBand 10736911 (-58) 20843345 37, tBand 11154198 (-68) 20843345 37, tBand 11692813 (-92) 19279203 92, tBand 12317858 (-143) 18686661 138, tBand 12768572 (-211) 17744405 288, tBand 13271063 (-359) 17101740 503, tBand 13784954 (-683) 16558436 857, tBand 14123378 (-1127) 15993947 1565, tBand 14430608 (-1917) 15871868 1915, tBand 14605378 (-2758) 15756989 2546, tBand 14798686 (-4592) 15646160 3693, tBand 14920082 (-7180) 15547914 5629, tBand 15017856 (-11323) 15464880 8914, tBand 15080910 (-16807) 15393654 14740, tBand 15125042 (-24490) 15340953 23576, tBand 15151001 (-33523) 15305217 35603, tBand 15166585 (-44331) 15279360 52322, tBand 15179951 (-62110) 15261388 75150])

def bandStage10 : BandStage :=
  ([347, 353, 359, 367, 379],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 9890462 (-58) 23285529 11, tBand 10321003 (-63) 20843345 37, tBand 10738290 (-73) 20843345 37, tBand 11276905 (-97) 19279203 92, tBand 11925133 (-151) 18686661 138, tBand 12390474 (-221) 17744405 288, tBand 12906601 (-375) 17101740 503, tBand 13440508 (-712) 16558436 857, tBand 13794975 (-1174) 15907065 1727, tBand 14128544 (-2050) 15727633 2205, tBand 14316413 (-2943) 15606898 2876, tBand 14523017 (-4942) 15489253 4115, tBand 14657839 (-7778) 15382739 6255, tBand 14766799 (-12463) 15292399 9852, tBand 14840370 (-18892) 15214424 16265, tBand 14892568 (-28067) 15154555 26390, tBand 14926485 (-40092) 15113089 40429, tBand 14946610 (-53705) 15082691 60511, tBand 14961710 (-74193) 15061466 87602])

def bandStage11 : BandStage :=
  ([383, 389, 401, 419, 431],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 9518993 (-63) 23285529 11, tBand 9949534 (-68) 20843345 37, tBand 10366821 (-78) 20843345 37, tBand 10905436 (-102) 19279203 92, tBand 11553664 (-156) 18686661 138, tBand 12052774 (-231) 17744405 288, tBand 12568901 (-385) 17101740 503, tBand 13122672 (-732) 16558436 857, tBand 13493762 (-1209) 15907065 1727, tBand 13840215 (-2105) 15607009 2505, tBand 14058323 (-3128) 15480943 3201, tBand 14264927 (-5127) 15358130 4490, tBand 14419117 (-8238) 15244946 6750, tBand 14535413 (-13153) 15146580 10617, tBand 14620651 (-20332) 15062676 17390, tBand 14680807 (-30582) 14996417 28285, tBand 14721453 (-44377) 14948241 44029, tBand 14749642 (-62340) 14913372 66451, tBand 14767566 (-85808) 14887952 97962])

def bandStage12 : BandStage :=
  ([439, 443, 449, 461, 463],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 0 0 23285529 11, tBand 9616788 (-73) 20843345 37, tBand 10034075 (-83) 20843345 37, tBand 10572690 (-107) 19279203 92, tBand 11220918 (-161) 18686661 138, tBand 11750278 (-241) 17744405 288, tBand 12266405 (-395) 17101740 503, tBand 12837969 (-752) 16558436 857, tBand 13223950 (-1244) 15907065 1727, tBand 13581943 (-2160) 15585326 2568, tBand 13827137 (-3313) 15372066 3551, tBand 14033741 (-5312) 15244626 4890, tBand 14205280 (-8698) 15125468 7270, tBand 14328148 (-13843) 15019911 11407, tBand 14423837 (-21772) 14930338 18565, tBand 14491121 (-33097) 14858354 30230, tBand 14537794 (-48662) 14803956 47729, tBand 14573208 (-70975) 14764907 72566, tBand 14594650 (-98585) 14735592 108597])

def bandStage13 : BandStage :=
  ([467, 479, 487, 491, 499],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 0 0 23285529 11, tBand 9307094 (-78) 20843345 37, tBand 9724381 (-88) 20843345 37, tBand 10262996 (-112) 19279203 92, tBand 10911224 (-166) 18686661 138, tBand 11468738 (-251) 17744405 288, tBand 11984865 (-405) 17101740 503, tBand 12572990 (-772) 16558436 857, tBand 12972830 (-1279) 15907065 1727, tBand 13341563 (-2215) 15585326 2568, tBand 13611967 (-3498) 15274073 3926, tBand 13818571 (-5497) 15142324 5315, tBand 14006257 (-9158) 15017606 7815, tBand 14135242 (-14533) 14905358 12222, tBand 14240658 (-23212) 14810204 19790, tBand 14314575 (-35612) 14732892 32225, tBand 14366858 (-52947) 14672525 51529, tBand 14408996 (-79610) 14629435 78856, tBand 14433758 (-111425) 14596380 119507])

def allStages : List BandStage := [bandStage0, bandStage1, bandStage2, bandStage3, bandStage4, bandStage5, bandStage6, bandStage7, bandStage8, bandStage9, bandStage10, bandStage11, bandStage12, bandStage13]

def allPs := finalPs [7,5] allStages

def computedBands := finalBands (fun j => initialBand j) allStages

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma checked_bands : checkBands [7,5] (fun j => initialBand j) allStages = true := by
  decide +kernel

lemma all_holds (j : Fin 31) : Holds allPs (computedBands j) :=
  checkBands_sound [7,5] (fun j => initialBand j) allStages (fun j => initial_holds j) checked_bands j

end RoughEstimate

namespace RoughEstimate
open Finset A202277Images

/- The following upper lines include the twelve exceptional candidates. -/
def upperLines : List (ℕ × ℕ) := [(30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (27272728,5420000000),
  (27272728,5420000000),
  (25668450,6640000000),
  (24325923,8470000000),
  (23285529,10910000000),
  (20843345,26770000000),
  (20843345,26770000000),
  (19279203,60320000000),
  (18686661,88380000000),
  (17744405,179880000000),
  (17101740,311030000000),
  (16558436,526970000000),
  (15907065,1057670000000),
  (15585326,1570680000000),
  (15274073,2399060000000),
  (15142324,3246350000000),
  (15017606,4771350000000),
  (14905358,7459620000000),
  (14810204,12076100000000),
  (14732892,19661450000000),
  (14672525,31436890000000),
  (14629435,48106360000000),
  (14596380,72903470000000)]

def upperLine (j : ℕ) := upperLines[j]?.getD (0,0)

lemma lines_check : ∀ j : Fin 31, (computedBands j).ua ≤ ((upperLine j.val).1:ℤ) ∧
    (computedBands j).ub+4200000000 ≤ ((upperLine j.val).2:ℤ) := by decide +kernel

lemma sieve_list : allPs.reverse = FiniteCore.primes := by decide +kernel

lemma rough_count (x : ℕ) : (rough FiniteCore.primes.toFinset x).card = cnt allPs 1 x := by
  unfold cnt
  congr 1
  ext n
  rw [mem_sift,← sieve_list]
  simp [rough,ok]

lemma core_upper (x j : ℕ) (hj : j<31) :
    350000000*(boundedCandidates FiniteCore.primes.toFinset x).card ≤
      (upperLine j).1*x+(upperLine j).2 := by
  let i : Fin 31 := ⟨j,hj⟩
  have h := (all_holds i 1 (by decide) x (by positivity)).2
  rw [Nat.floor_natCast] at h
  have exc : (insert 3 (FiniteCore.primes.toFinset.filter fun p => p%24=19)).card ≤ 12 := by
    decide +kernel
  have hs : (boundedCandidates FiniteCore.primes.toFinset x).card ≤
      (candidates FiniteCore.primes.toFinset x).card := Finset.card_le_card Finset.inter_subset_left
  have hb : (boundedCandidates FiniteCore.primes.toFinset x).card ≤ cnt allPs 1 x+12 := by
    have hu := card_union_le (rough FiniteCore.primes.toFinset x)
      (insert 3 (FiniteCore.primes.toFinset.filter fun p => p%24=19))
    rw [rough_count] at hu
    exact hs.trans (hu.trans (Nat.add_le_add_left exc _))
  have hq : ((boundedCandidates FiniteCore.primes.toFinset x).card:ℚ) ≤ cnt allPs 1 x+12 := by
    exact_mod_cast hb
  have line := lines_check i
  have hla : ((computedBands i).ua:ℚ) ≤ (upperLine j).1 := by exact_mod_cast line.1
  have hlb : ((computedBands i).ub:ℚ)+4200000000 ≤ (upperLine j).2 := by exact_mod_cast line.2
  have hresult : (350000000:ℚ)*(boundedCandidates FiniteCore.primes.toFinset x).card ≤
      (upperLine j).1*(x:ℚ)+(upperLine j).2 := by
    linarith [mul_le_mul_of_nonneg_right hla (Nat.cast_nonneg (α:=ℚ) x)]
  exact_mod_cast hresult

end RoughEstimate

namespace RoughEstimate
open Finset ArithmeticFunction A202277Images

/- Choose an upper line separately for each of the first one hundred square factors. The remaining reciprocal-square sum telescopes. -/
def tailBand (t : ℕ) : ℕ :=
  if t=1 then 24 else if t≤3 then 21 else if t≤7 then 18 else if t≤16 then 16 else 12

def rowRate (t : ℕ) : ℚ :=
  let b := upperLine (tailBand t)
  ((b.1:ℚ)/(350000000*sqDen t)) + (b.2:ℚ)/(350000000*16000000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma rates_checked : ∑ t ∈ Icc 1 100, rowRate t ≤ 637/10000 := by decide +kernel

lemma rate_bound (m t : ℕ) (hm : 16000000≤ m) (ht : 0<t) :
    ((boundedCandidates FiniteCore.primes.toFinset (m / sigma 1 (t^2))).card:ℚ) ≤
    rowRate t*m := by
  let b := upperLine (tailBand t)
  have hj : tailBand t<31 := by unfold tailBand; split_ifs <;> decide
  have h : (350000000:ℚ)*(boundedCandidates FiniteCore.primes.toFinset
        (m / sigma 1 (t^2))).card ≤ (b.1:ℚ)*(m/sigma 1 (t^2):ℕ)+b.2 := by
    exact_mod_cast core_upper (m / sigma 1 (t^2)) (tailBand t) hj
  have hd := Nat.cast_div_le (α:=ℚ) (m:=m) (n:=sigma 1 (t^2))
  have hmult := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) b.1)
  have hmq : (16000000:ℚ)≤ m := by exact_mod_cast hm
  have hb := mul_le_mul_of_nonneg_right hmq (Nat.cast_nonneg (α:=ℚ) b.2)
  have hσ : (sigma 1 (t^2):ℚ) ≠ 0 := by
    have h₂ : 0<t^2 := by positivity
    exact_mod_cast (h₂.trans_le (self_le_sigma _ h₂)).ne'
  change _ ≤ ((b.1:ℚ)/(350000000*sqDen t)+(b.2:ℚ)/(350000000*16000000))*m
  rw [sqDen_eq,add_mul]
  rw [show (b.1:ℚ)/(350000000*(sigma 1 (t^2):ℚ))*m =
    b.1*(m/(sigma 1 (t^2):ℚ))/350000000 by ring]
  linarith

lemma large_no_hit (m : ℕ) (hm : 16000000≤ m) : countSigmaLe m + (values m).card < m := by
  have hp := PreimageEstimate.upper_large m
  have hz : ∀ p ∈ FiniteCore.primes.toFinset, p.Prime ∧ p%12≠1 := by
    decide +kernel
  have hv := values_bound_split m 100 0 (Nat.zero_le _) FiniteCore.primes.toFinset hz
  have vq := Nat.cast_le (α:=ℚ).mpr hv
  have hrows := sum_le_sum (s:=Icc 1 100) (fun t ht => rate_bound m t hm (mem_Icc.mp ht).1)
  have htail := row_tail m 100 (by decide)
  rw [← sum_mul] at hrows
  have hr := mul_le_mul_of_nonneg_right rates_checked (Nat.cast_nonneg (α:=ℚ) m)
  have hroot : 4000*m.sqrt ≤ m := by
    have hs : 4000 ≤ m.sqrt := Nat.le_sqrt.mpr hm
    exact (Nat.mul_le_mul_right m.sqrt hs).trans (Nat.sqrt_le m)
  have hsmall : (m/2).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
  have hpq : (1000000:ℚ)*countSigmaLe m ≤ 681801*m+15592000000 := by exact_mod_cast hp
  have hm' : (16000000:ℚ)≤ m := by exact_mod_cast hm
  have hs' : (4000:ℚ)*m.sqrt ≤ m := by exact_mod_cast hroot
  have hs'' : ((m/2).sqrt:ℚ) ≤ m.sqrt := by exact_mod_cast hsmall
  have hhole := Nat.cast_nonneg (α:=ℚ) (baseHoles 0).card
  have hdiv := Nat.cast_div_le (α:=ℚ) (m:=m) (n:=24)
  push_cast at vq htail
  have final : (countSigmaLe m : ℚ)+(values m).card < m := by
    linarith
  exact_mod_cast final

end RoughEstimate

namespace PreimageEstimate

open Finset

lemma identity_card (m z : ℕ) (hz : 0 < z) : (cut id m z).card = m/z := by
  have h : cut id m z = Icc 1 (m/z) := by
    ext n
    rw [mem_cut (f := id) (fun _ => le_rfl) hz, Finset.mem_Icc, Nat.le_div_iff_mul_le hz]
    simp [Nat.mul_comm]
    omega
  rw [h,Nat.card_Icc,Nat.add_sub_cancel]

lemma odd_error (m v : ℕ) (hv : 0 < v) :
    |2*((m/v : ℕ):ℚ) - 2*((m/(v*2) : ℕ):ℚ) - (m:ℚ)/v| ≤ 1 := by
  have qrem := Nat.mod_lt (m/v) (by decide : 0<2)
  have qdiv := Nat.mod_add_div (m/v) 2
  have hq1 : 2*((m/v)/2) ≤ m/v := by omega
  have hq2 : m/v ≤ 2*((m/v)/2)+1 := by omega
  have hu : (((m/v : ℕ) : ℚ) * v) ≤ m := by exact_mod_cast Nat.div_mul_le_self m v
  have hl : (m : ℚ) < (((m/v : ℕ) : ℚ)+1)*v := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (m/v))
  have hv' : (0:ℚ)<v := by exact_mod_cast hv
  have hu' := (le_div_iff₀ hv').mpr hu
  have hl' := (div_lt_iff₀ hv').mpr hl
  rw [← Nat.div_div_eq_div_mul]
  have hq1' : (2 : ℚ) * (((m/v)/2 : ℕ):ℚ) ≤ ((m/v : ℕ):ℚ) := by exact_mod_cast hq1
  have hq2' : ((m/v : ℕ):ℚ) ≤ 2 * (((m/v)/2 : ℕ):ℚ)+1 := by exact_mod_cast hq2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma two_control (k a : ℕ) (ha : 0<a) :
    Controlled (layer 2 id k a) (coefficient 2 k a) ((k : ℚ)+1) := by
  induction k generalizing a with
  | zero =>
    simpa using layer_control (p:=2) (by decide) (f:=id) (fun _ => le_rfl)
      (fun _ => rfl) base_control 0 a ha
  | succ k ih =>
    intro m z hz
    have hr := layer_recurrence (p:=2) (by decide) (f:=id)
      (fun _ => le_rfl) (fun _ => rfl) k m z a hz ha
    have zpos := Nat.mul_pos hz ha
    have z2pos := Nat.mul_pos zpos (by decide : 0<2)
    rw [← Nat.mul_assoc,identity_card _ _ z2pos,identity_card _ _ zpos] at hr
    have hq : ((cut (layer 2 id (k+1) a) m z).card : ℚ) +
        ((m/((z*a)*2) : ℕ):ℚ) = ((m/(z*a) : ℕ):ℚ) + (cut (layer 2 id k (2*a+1)) m z).card := by
      exact_mod_cast hr
    have hb := odd_error m (z*a) zpos
    have hi := ih (2*a+1) (Nat.succ_pos _) m z hz
    have he : deviation (layer 2 id (k+1) a) (coefficient 2 (k+1) a) m z =
        (2*((m/(z*a) : ℕ):ℚ) - 2*((m/(z*a*2) : ℕ):ℚ) - (m:ℚ)/(z*a : ℕ)) +
        deviation (layer 2 id k (2*a+1)) (coefficient 2 k (2*a+1)) m z := by
      simp only [deviation,coefficient,Nat.cast_mul,Nat.cast_ofNat]
      rw [show ((cut (layer 2 id (k+1) a) m z).card : ℚ) =
          ((m/(z*a) : ℕ):ℚ) + (cut (layer 2 id k (2*a+1)) m z).card - ((m/(z*a*2) : ℕ):ℚ)
          by linarith]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hb hi).trans (by push_cast; linarith))

def tightError : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (p,k)::l =>
    if p=2 ∧ l=[] then (k:ℚ)+1 else (2*(k:ℚ)+1) * tightError l

lemma tight_control (l : List (ℕ × ℕ)) (hv : valid l = true) :
    Controlled (cost l) (slope l) (tightError l) := by
  induction l with
  | nil => exact base_control
  | cons pk l ih =>
    rcases pk with ⟨p,k⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,hcop⟩,hl⟩ := hv
    by_cases h : p=2 ∧ l=[]
    · obtain ⟨rfl,rfl⟩ := h
      simpa [cost,slope,tightError] using two_control k 1 Nat.one_pos
    · have hr := (cap_correct l hl).1
      simpa only [cost,slope,tightError,if_neg h] using
        layer_control hp.pos hr.grows (hr.scaled p hcop) (ih hl) k 1 Nat.one_pos

lemma tight_integral (l : List (ℕ × ℕ)) (hv : valid l = true) (A B E : ℕ) (hB : 0<B)
    (hc : slope l ≤ (A : ℚ)/B) (he : (tightError l-1)/2 ≤ (E : ℚ))
    (m : ℕ) : B*countSigmaLe m ≤ A*m + B*E := by
  have hcv := tight_control l hv m 1 Nat.one_pos
  have ha := (abs_le.mp hcv).2
  simp only [deviation,Nat.cast_one,div_one] at ha
  have hnum : countSigmaLe m ≤ (cut (cost l) m 1).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    have hpos : 0 < n := (mem_Icc.mp hi).1
    exact mem_filter.mpr ⟨hi,by simpa only [one_mul] using
      (rep_sigma (cap_correct l hv).1 hpos).trans hs⟩
  have hn : (countSigmaLe m : ℚ) ≤ (cut (cost l) m 1).card := by exact_mod_cast hnum
  have hq : (0:ℚ)<B := by exact_mod_cast hB
  have hc' := mul_le_mul_of_nonneg_right hc (show (0:ℚ) ≤ m by positivity)
  have hb : (countSigmaLe m : ℚ) ≤ (A:ℚ)/B*m + E := by linarith
  have hmul := mul_le_mul_of_nonneg_left hb hq.le
  rw [mul_add, ← mul_assoc, show (B:ℚ)*(A/B) = A by field_simp] at hmul
  exact_mod_cast hmul

end PreimageEstimate

namespace A202277Bridge

open Finset A202277Images PreimageEstimate

def denTable : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 13
  | 4 => 31
  | 5 => 31
  | 6 => 91
  | 7 => 57
  | 8 => 127
  | 9 => 121
  | 10 => 217
  | 11 => 133
  | 12 => 403
  | 13 => 183
  | 14 => 399
  | 15 => 403
  | 16 => 511
  | 17 => 307
  | 18 => 847
  | 19 => 381
  | 20 => 961
  | 21 => 741
  | 22 => 931
  | 23 => 553
  | 24 => 1651
  | 25 => 781
  | 26 => 1281
  | 27 => 1093
  | 28 => 1767
  | 29 => 871
  | 30 => 2821
  | 31 => 993
  | 32 => 2047
  | 33 => 1729
  | 34 => 2149
  | 35 => 1767
  | 36 => 3751
  | 37 => 1407
  | 38 => 2667
  | 39 => 2379
  | 40 => 3937
  | 41 => 1723
  | 42 => 5187
  | 43 => 1893
  | 44 => 4123
  | 45 => 3751
  | 46 => 3871
  | 47 => 2257
  | 48 => 6643
  | 49 => 2801
  | 50 => 5467
  | 51 => 3991
  | 52 => 5673
  | 53 => 2863
  | 54 => 7651
  | 55 => 4123
  | 56 => 7239
  | 57 => 4953
  | 58 => 6097
  | 59 => 3541
  | 60 => 12493
  | 61 => 3783
  | 62 => 6951
  | 63 => 6897
  | 64 => 8191
  | _ => 0

def den (t : ℕ) : ℕ := if t  ≤  64 then denTable t else t^2

lemma den_spec (t : ℕ) (ht : 0< t) :
    0 < den t ∧ den t  ≤  ArithmeticFunction.sigma 1 (t^2) := by
  by_cases h : t  ≤  64
  · have hs : ∀ i : Fin 65, denTable i = sqDen i := by decide +kernel
    rw [den,if_pos h,hs ⟨t,by omega⟩,sqDen_eq]
    exact ⟨by positivity,le_rfl⟩
  · rw [den,if_neg h]
    have hpos : 0< t^2 := by positivity
    exact ⟨hpos,self_le_sigma _ hpos⟩

lemma candidates_mono (Z : Finset ℕ) {x y : ℕ} (h : x  ≤  y) :
    boundedCandidates Z x ⊆ boundedCandidates Z y := by
  intro r hr
  obtain ⟨hc,hi⟩ := mem_inter.mp hr
  have hiy : r ∈ Icc 1 y := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h⟩
  refine mem_inter.mpr ⟨?_,hiy⟩
  rcases mem_union.mp hc with hr | hr
  · exact mem_union_left _ (mem_filter.mpr ⟨hiy,(mem_filter.mp hr).2⟩)
  · exact mem_union_right _ hr

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f (n+1)

lemma sumUp_eq (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ t ∈ Icc 1 n, f t := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp,ih,Finset.sum_Icc_succ_top (by omega : 1≤n+1)]

def rest (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  sumUp (fun t => if t=1 then 0 else f (u/den t)) u.sqrt

lemma rows_separate (m u E H : ℕ) (hm : m ≤ u) (hE : E ≤ m) (hH : H ≤ (baseHoles E).card)
    (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (f : ℕ → ℕ) (hf : ∀ x ≤ u, (boundedCandidates Z x).card ≤ f x) :
    (values m).card + H ≤ 6*(m/24+1) + (u/2).sqrt + (boundedCandidates Z m).card + rest f u := by
  have hrows := values_bound_full m E hE Z hZ
  have hs : (∑ t ∈ Icc 1 m.sqrt, (boundedCandidates Z (m/ArithmeticFunction.sigma 1 (t^2))).card) ≤
      (boundedCandidates Z m).card + rest f u := by
    calc
      _ ≤ ∑ t ∈ Icc 1 m.sqrt, ((if t=1 then (boundedCandidates Z m).card else 0) +
          (if t=1 then 0 else f (u/den t))) := by
        apply sum_le_sum
        intro t ht
        by_cases h : t=1
        · subst t; simp [ArithmeticFunction.sigma_one]
        · simp only [if_neg h,zero_add]
          have hden := den_spec t (mem_Icc.mp ht).1
          apply (card_le_card (candidates_mono Z _)).trans (hf _ (Nat.div_le_self _ _))
          exact (Nat.div_le_div_right hm).trans (Nat.div_le_div_left hden.2 hden.1)
      _ ≤ _ := by
        rw [sum_add_distrib,rest,sumUp_eq]
        apply add_le_add
        · simp only [Finset.sum_ite_eq',Finset.mem_Icc,le_refl,true_and]
          split <;> omega
        · apply sum_le_sum_of_subset
          exact fun t ht => mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans (Nat.sqrt_le_sqrt hm)⟩
  have hb := Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=2) hm)
  omega

def cBudget (x : ℕ) : ℕ :=
  if x ≤ 4095 then smallC x else min ((43*x+230000)/1000) ((46*x+80000)/1000)

lemma cBudget_sound (Z : Finset ℕ)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000) (x : ℕ) (hx : x ≤ 16000000) :
    (boundedCandidates Z x).card ≤ cBudget x := by
  rw [cBudget]
  split
  · exact hsmall x ‹_›
  · obtain ⟨a,b⟩ := hmedium x hx
    omega

def cSlope (second : Bool) : ℕ := if second then 46000 else 43000
def cError (second : Bool) : ℕ := if second then 80 else 230

lemma cLine_sound {x n : ℕ} (hs : 1000*n ≤ 43*x+230000 ∧ 1000*n ≤ 46*x+80000)
    (s : Bool) : 1000000*n ≤ cSlope s*x + 1000000*cError s := by
  cases s <;> simp [cSlope,cError] <;> omega

end A202277Bridge

namespace A202277Bridge

open A202277Images PreimageEstimate

def pLayout : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 1), (5, 1), (3, 2), (2, 4)]
  | 1 => [(11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 2 => [(13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 3)]
  | 3 => [(13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 4 => [(17, 1), (13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 5 => [(17, 1), (13, 1), (11, 1), (7, 1), (5, 2), (3, 3), (2, 5)]
  | _ => []

def pRate : ℕ → ℕ
  | 0 => 694548
  | 1 => 689286
  | 2 => 686416
  | 3 => 685499
  | 4 => 683259
  | 5 => 681801
  | _ => 0

def pBias : ℕ → ℕ
  | 0 => 112
  | 1 => 337
  | 2 => 810
  | 3 => 1012
  | 4 => 3037
  | 5 => 8505
  | _ => 0


lemma pLine_sound (i : ℕ) (hi : i < 6) (m : ℕ) :
    1000000*countSigmaLe m ≤ pRate i*m + 1000000*pBias i := by
  apply tight_integral (pLayout i) _ (pRate i) 1000000 (pBias i) (by decide)
  all_goals interval_cases i <;> decide +kernel

abbrev Band := ℕ × ℕ × Bool

def checkBand (l h : ℕ) (b : Band) : Bool :=
  decide (b.1 ≤ 16000000 ∧ b.2.1 < 6 ∧ 4*(pRate b.2.1+cSlope b.2.2) ≤ 3000000 ∧
    4000000*(pBias b.2.1+cError b.2.2) + 1000000*(24+4*((b.1/2).sqrt+rest cBudget b.1)) <
      (3000000-4*(pRate b.2.1+cSlope b.2.2))*l + 4000000*h)

lemma band_sound (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (m l E H : ℕ) (b : Band) (hl : l ≤ m) (hu : m ≤ b.1) (hE : E ≤ m)
    (hH : H ≤ (baseHoles E).card) (hcheck : checkBand l H b = true) :
    countSigmaLe m + (values m).card < m := by
  rcases b with ⟨u,i,j⟩
  simp only [checkBand,decide_eq_true_eq] at hcheck
  obtain ⟨hub,hi,ha,ht⟩ := hcheck
  have hv := rows_separate m u E H hu hE hH Z hZ cBudget
    (fun x hx => cBudget_sound Z hsmall hmedium x (hx.trans hub))
  have hp := pLine_sound i hi m
  have hc := cLine_sound (hmedium m (hu.trans hub)) j
  have hf := Nat.div_mul_le_self m 24
  have he : (3000000-4*(pRate i+cSlope j))*m + 4*(pRate i+cSlope j)*m = 3000000*m := by
    rw [←Nat.add_mul,Nat.sub_add_cancel ha]
  have hg := Nat.mul_le_mul_left (3000000-4*(pRate i+cSlope j)) hl
  nlinarith only [hv,hp,hc,hf,he,hg,ht]

def checkBands (h top : ℕ) : ℕ → List Band → Bool
  | l,[] => decide (top < l)
  | l,b::bs => checkBand l h b && checkBands h top (b.1+1) bs

lemma bands_sound (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (m E H top : ℕ) (hE : E ≤ m) (hH : H ≤ (baseHoles E).card) (hm : m ≤ top)
    (l : ℕ) (bs : List Band) (hl : l ≤ m) (hc : checkBands H top l bs = true) :
    countSigmaLe m + (values m).card < m := by
  induction bs generalizing l with
  | nil =>
    simp only [checkBands,decide_eq_true_eq] at hc
    omega
  | cons b bs ih =>
    simp only [checkBands,Bool.and_eq_true] at hc
    by_cases h : m ≤ b.1
    · exact band_sound Z hZ hsmall hmedium m l E H b hl h hE hH hc.1
    · exact ih (b.1+1) (by omega) hc.2

def lowerBands : List Band :=
  [(32767,0,true)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower_pass : checkBands 1260 32767 16384 lowerBands = true := by decide +kernel

def upperBands : List Band :=
  [(93588,0,true),(131043,1,false),(159840,1,false),(182461,1,false),(202852,2,false),
    (221672,2,false),(237397,3,false),(252940,3,false),(268323,3,false),(283044,3,false),
    (297309,3,false),(311295,3,false),(324899,3,false),(338589,3,false),(352702,3,false),
    (366932,3,false),(379547,3,false),(392748,3,false),(405999,3,false),(419838,3,false),
    (433999,3,false),(448785,3,false),(464047,3,false),(479912,3,false),(495615,3,false),
    (511167,3,false),(525425,3,false),(540630,3,false),(554761,3,false),(570151,3,false),
    (586130,3,false),(602818,3,false),(620681,3,false),(640242,3,false),(660454,3,false),
    (681999,3,false),(704885,3,false),(729863,3,false),(755026,3,false),(782697,3,false),
    (812496,3,false),(844930,3,false),(880046,3,false),(916026,3,false),(956724,4,false),
    (1006446,4,false),(1067744,4,false),(1141636,4,false),(1231939,4,false),(1339757,4,false),
    (1472327,4,false),(1633983,4,false),(1830366,4,false),(2076658,4,false),(2382771,4,false),
    (2771430,4,false),(3261790,4,false),(3883684,4,false),(4688077,5,false),(5791120,5,false),
    (7308134,5,false),(9414187,5,false),(12356364,5,false),(16000000,5,false)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma upper_pass : checkBands 2683 16000000 32768 upperBands = true := by decide +kernel


lemma medium_bridge (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (h₁ : 1260 ≤ (baseHoles 16384).card) (h₂ : 2683 ≤ (baseHoles 32768).card)
    (m : ℕ) (hl : 16384 ≤ m) (hu : m ≤ 16000000) :
    countSigmaLe m + (values m).card < m := by
  by_cases h : m ≤ 32767
  · exact bands_sound Z hZ hsmall hmedium m 16384 1260 32767 hl h₁ h
      16384 lowerBands hl lower_pass
  · exact bands_sound Z hZ hsmall hmedium m 32768 2683 16000000 (by omega) h₂ hu
      32768 upperBands (by omega) upper_pass

end A202277Bridge

private lemma tail_negative (m : ℕ) (hm : 16384 < m) : a m < 0 := by
  have hlt : countSigmaLe m + (A202277Images.values m).card < m := by
    by_cases hl : 16000000 ≤ m
    · exact RoughEstimate.large_no_hit m hl
    · exact A202277Bridge.medium_bridge FiniteCore.primes.toFinset (by decide +kernel)
        FiniteCore.small_bound FiniteCore.medium FiniteSigma.holes_16384
        FiniteSigma.holes_32768 m (by omega) (by omega)
  have hc := A202277Images.values_complement m
  unfold a
  omega

private lemma all_bounds (m : ℕ) (hp : 1 ≤ m) :
    a m ≤ 15 ∧ (a m = 15 ↔ m = 195 ∨ m = 403 ∨ m = 434) ∧ (687 ≤ m → a m < 0) := by
  by_cases hm : m ≤ 16384
  · exact FiniteSigma.finiteBounds m hp hm
  have hn := tail_negative m (by omega)
  exact ⟨by omega, ⟨by omega, by omega⟩, fun _ => hn⟩

private theorem target_proof :
    (∀ n ≥ 1, a n ≤ 15) ∧ {n : ℕ | 1 ≤ n ∧ a n = 15} = {195, 403, 434} ∧
      ∀ n ≥ 687, a n < 0 := by
  refine ⟨fun n hn => (all_bounds n hn).1, ?_, fun n hn => (all_bounds n (by omega)).2.2 hn⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, ha⟩
    exact (all_bounds n hn).2.1.mp ha
  · intro h
    have hn : 1 ≤ n := by omega
    exact ⟨hn, (all_bounds n hn).2.1.mpr h⟩

end OMA.S_oeis_a202275

theorem OMA.solution : type_of% @OMA.S_oeis_a202275.main :=
  OMA.S_oeis_a202275.target_proof
