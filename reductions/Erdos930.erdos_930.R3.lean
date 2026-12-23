import FormalConjectures.ErdosProblems.«930»

-- Reduction Erdos930.erdos_930.R3 of Erdős Problem 930
-- Credit: @minimumnz
/-!
If N bounds all right endpoints and every full block of G consecutive
positive integers up to N contains a prime, a perfect power forces
(total length)^2 ≤ 11^r N G. See localization below.

Sample primes at spacing G in the last half of each interval. Each prime
must divide a later term, say t*p in interval j. Encode it by j, t and
the G-block containing t*p relative to the start of j. This encoding
is injective. Multiplying the count by the current endpoint gives a
triangular inequality for the weights (endpoint times length), which
controls the total length by descending induction. In particular only
unions of vanishing density need to be considered asymptotically.
-/

namespace OMA.R_Erdos930_erdos_930_R3

open Finset Erdos930

/-- Sublinear maximal prime gaps. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
  ∃ G : ℕ, 0 < G ∧ d*G ≤ N ∧
    ∀ x : ℕ, x+G ≤ N → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+G

/-- It suffices to rule out products from unions of arbitrarily small fixed density. -/
def H2 : Prop := ∀ r : ℕ, 0 < r → ∃ d k : ℕ, 0 < d ∧ ∀ a b : Fin r → ℕ,
  (∀ i, 0 < a i ∧ a i + k ≤ b i + 1) →
  (∀ i j, i < j → b i < a j) →
  (∃ i, d * (∑ j, (b j + 1 - a j)) ≤ b i) →
  ¬ IsPower (∏ i, ∏ x ∈ Icc (a i) (b i), x)

section
variable {r : ℕ} {a b : Fin r → ℕ}

/-- A prime in the last half of a block must have a multiple in a later block. -/
lemma collision (ha : ∀ i, 0 < a i)
    (ord : ∀ i j, i < j → b i < a j)
    (power : IsPower (∏ i, ∏ x ∈ Icc (a i) (b i), x))
    {i : Fin r} {p : ℕ} (hp : p.Prime) (hl : a i ≤ p) (hu : p ≤ b i) (hh : b i < 2*p) :
    ∃ j : Fin r, i < j ∧ ∃ t : ℕ, 0 < t ∧ a j ≤ t*p ∧ t*p ≤ b j := by
  by_contra! none
  have pos : ∀ j, ∀ x ∈ Icc (a j) (b j), 0 < x :=
    fun j x h => (ha j).trans_le (mem_Icc.mp h).1
  have only : ∀ j, ∀ x ∈ Icc (a j) (b j), p ∣ x → j = i ∧ x = p := by
    intro j x hx h
    have he := pos j x hx
    obtain ⟨l,u⟩ := mem_Icc.mp hx
    rcases lt_trichotomy j i with lt|eq|gt
    · have := Nat.le_of_dvd he h
      have := ord j i lt
      omega
    · subst j
      exact ⟨rfl,Nat.eq_of_dvd_of_lt_two_mul he.ne' h (u.trans_lt hh)⟩
    · obtain ⟨t,rfl⟩ := h
      rw [mul_comm] at he l u
      have ht : 0 < t := Nat.pos_of_ne_zero fun ht => by simp [ht] at he
      exact False.elim ((none j gt t ht l).not_ge u)
  have val : (∏ j, ∏ x ∈ Icc (a j) (b j), x).factorization p = 1 := by
    rw [Nat.factorization_prod_apply (fun j _ => (prod_pos (pos j)).ne')]
    rw [sum_eq_single i]
    · rw [Nat.factorization_prod_apply (fun x h => (pos i x h).ne'), sum_eq_single p]
      · exact hp.factorization_self
      · exact fun x hx ne => Nat.factorization_eq_zero_of_not_dvd fun h => ne (only i x hx h).2
      · exact fun h => (h (mem_Icc.mpr ⟨hl,hu⟩)).elim
    · intro j _ hj
      rw [Nat.factorization_prod_apply (fun x h => (pos j x h).ne')]
      exact sum_eq_zero fun x hx => Nat.factorization_eq_zero_of_not_dvd fun h => hj (only j x hx h).1
    · simp
  obtain ⟨m,l,h,e⟩ := power
  rw [← e,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at val
  exact (ne_of_gt h) (Nat.eq_one_of_dvd_one ⟨_,val.symm⟩)

lemma spaced {A B N G d : ℕ} (ha : 0 < A) (hd : d*(4*G) ≤ B+1-A)
    (hN : B ≤ N) (hg : 0 < G)
    (gap : ∀ x : ℕ, x+G ≤ N → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+G) :
    ∃ P : Fin d → ℕ, (∀ s, (P s).Prime ∧ A ≤ P s ∧ P s ≤ B ∧ B < 2*P s) ∧
      ∀ s t, s < t → P t + G ≤ P s := by
  have aux : ∀ s : Fin d, ∃ p : ℕ, p.Prime ∧ A ≤ p ∧ p ≤ B ∧ B < 2*p ∧
      B < p + (2*s.val+1)*G ∧ p + (2*s.val)*G ≤ B := by
    intro s
    have he := Nat.mul_le_mul_right G (show (2*s.val+1)*2 ≤ d*4 by omega)
    have hl : 2*((2*s.val+1)*G) ≤ B+1-A ∧ G ≤ (2*s.val+1)*G :=
      ⟨by nlinarith,by nlinarith⟩
    have h₀ : (2*s.val+1)*G = 2*s.val*G+G := by ring
    obtain ⟨p,hp,l,u⟩ := gap (B - (2*s.val+1)*G) (by omega)
    exact ⟨p,hp,by omega,by omega,by omega,by omega,by omega⟩
  choose P hP using aux
  refine ⟨P,fun s => ⟨(hP s).1,(hP s).2.1,(hP s).2.2.1,(hP s).2.2.2.1⟩,?_⟩
  intro s t h
  have hs := (hP s).2.2.2.2.1
  have ht := (hP t).2.2.2.2.2
  have := Nat.mul_le_mul_right G (show 2*s.val+2 ≤ 2*t.val by omega)
  nlinarith

lemma separate {G p q t A : ℕ} (hg : 0 < G) (h : p+G ≤ q) (ht : 0 < t)
    (ha : A ≤ t*p) :
    (t*p-A)/G < (t*q-A)/G := by
  have hp : t*p + G ≤ t*q := by nlinarith [Nat.mul_le_mul_left t h]
  have hr := Nat.div_mul_le_self (t*p-A) G
  have hl := Nat.lt_div_mul_add (a:=t*q-A) hg
  by_contra! hn
  have := Nat.mul_le_mul_right G hn
  omega

lemma capacity {G d B A C : ℕ} (hg : 0 < G) (hb : 0 < B)
    {P t : Fin d → ℕ} (hs : ∀ s u, s < u → P u + G ≤ P s)
    {S : Finset (Fin d)}
    (h : ∀ s ∈ S, 0 < t s ∧ B < 2*P s ∧ A ≤ t s * P s ∧ t s * P s ≤ C) :
    B * G * S.card ≤ 2*(C*(C+1-A) + C*G) := by
  have card : S.card ≤ (2*C/B)*((C+1-A)/G+1) := by
    let f := fun s => (t s - 1,(t s*P s - A)/G)
    have aux : S.card ≤ ((range (2*C/B)) ×ˢ (range ((C+1-A)/G+1))).card := by
      apply card_le_card_of_injOn f
      · intro s hmem
        obtain ⟨ht,hb',ha,hu⟩ := h s hmem
        have ht' : t s ≤ 2*C/B := by
          rw [Nat.le_div_iff_mul_le hb]
          nlinarith [Nat.mul_le_mul_left (t s) hb'.le]
        simp only [mem_coe,f,mem_product,mem_range]
        exact ⟨by omega,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
      · intro s h₁ u h₂ he
        obtain ⟨ht,_,ha,_⟩ := h s h₁
        obtain ⟨ht',_,ha',_⟩ := h u h₂
        obtain ⟨l,v⟩ := Prod.mk.inj he
        have e : t s = t u := by omega
        rw [e] at v ha
        rcases lt_trichotomy s u with lt|eq|gt
        · exact ((separate hg (hs s u lt) ht' ha').ne v.symm).elim
        · exact eq
        · exact ((separate hg (hs u s gt) ht' ha).ne v).elim
    simpa only [card_product,card_range] using aux
  calc
    _ ≤ B*G*((2*C/B)*((C+1-A)/G+1)) := Nat.mul_le_mul_left _ card
    _ = (B*(2*C/B)) * (G*((C+1-A)/G)+G) := by ring
    _ ≤ 2*C * ((C+1-A)+G) :=
      Nat.mul_le_mul (Nat.mul_div_le _ _) (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
    _ = _ := by ring

lemma charge {G N : ℕ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (ord : ∀ i j, i < j → b i < a j)
    (power : IsPower (∏ i, ∏ x ∈ Icc (a i) (b i), x))
    (hN : ∀ i, b i ≤ N) (hg : 0 < G)
    (gap : ∀ x : ℕ, x+G ≤ N → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+G) (i : Fin r) :
    b i*(b i+1-a i) ≤ 4*N*G +
      ∑ j ∈ Ioi i, 8*(b j*(b j+1-a j) + b j*G) := by
  let d := (b i+1-a i)/(4*G)
  have hb := (ha i).trans_le (hab i)
  obtain ⟨P,hP,hs⟩ := spaced (d:=d) (ha i) (Nat.div_mul_le_self _ _) (hN i) hg gap
  have aux := fun s => collision ha ord power (hP s).1 (hP s).2.1 (hP s).2.2.1 (hP s).2.2.2
  choose J hJ t ht ht' ht'' using aux
  have e : d = ∑ j ∈ Ioi i, #{s ∈ (univ : Finset (Fin d)) | J s = j} := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_eq_sum_card_fiberwise (s:=univ) (t:=Ioi i) (f:=J) fun s _ => mem_Ioi.mpr (hJ s))
  have bound : 4 * (b i * G) * d ≤ ∑ j ∈ Ioi i, 8*(b j*(b j+1-a j) + b j*G) := by
    conv_lhs => rhs; rw [e]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    have v := capacity (t:=t) (A:=a j) (C:=b j) (S:=univ.filter fun s => J s = j)
      hg hb hs (by
        intro s h
        rw [← (mem_filter.mp h).2]
        exact ⟨ht s,(hP s).2.2.2,ht' s,ht'' s⟩)
    linarith
  have v : b i+1-a i < d*(4*G) + 4*G := Nat.lt_div_mul_add (by positivity)
  nlinarith [Nat.mul_le_mul_left (b i) v.le, Nat.mul_le_mul_right G (hN i)]

/-- A triangular system of weighted length bounds controls the square of the total length. -/
lemma triangular (L W : Fin r → ℕ) (X : ℕ) (h : ∀ i, L i ^ 2 ≤ W i)
    (c : ∀ i, W i ≤ 4*X + ∑ j ∈ Ioi i, 8*(W j + X)) :
    (∑ i, L i)^2 ≤ 11^r * X := by
  let S := fun n : ℕ => (univ : Finset (Fin r)).filter (fun i => r ≤ i.val+n)
  have aux : ∀ n : ℕ, n ≤ r →
      (∑ i ∈ S n, L i)^2 ≤ 11^n*X ∧
      4*X + (∑ j ∈ S n, 8*(W j + X)) ≤ 4*(11^n*X) := by
    intro n
    induction n with
    | zero =>
      have he : S 0 = ∅ := by ext i; simp [S,i.isLt]
      simp [he]
    | succ n ih =>
      intro hn
      obtain ⟨hs,hw⟩ := ih (by omega)
      let i : Fin r := ⟨r-1-n,by omega⟩
      have hi : i.val = r-1-n := rfl
      have eq : Ioi i = S n := by
        ext j
        simp only [mem_Ioi,Fin.lt_def,S,mem_filter,mem_univ,true_and]
        omega
      have em : i ∉ S n := by rw [← eq]; simp
      have es : S (n+1) = insert i (S n) := by
        ext j
        simp only [S,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
        omega
      have ci := c i
      rw [eq] at ci
      have ex : X ≤ 11^n*X := Nat.le_mul_of_pos_left _ (by positivity)
      rw [es,sum_insert em,sum_insert em,pow_succ 11 n]
      constructor
      · nlinarith [h i,sq_nonneg ((L i:ℤ) - ↑(∑ j ∈ S n, L j))]
      · linarith
  have e : S r = univ := by ext i; simp [S]
  simpa only [e] using (aux r le_rfl).1

lemma localization {G N : ℕ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (ord : ∀ i j, i < j → b i < a j)
    (power : IsPower (∏ i, ∏ x ∈ Icc (a i) (b i), x))
    (hN : ∀ i, b i ≤ N) (hg : 0 < G)
    (gap : ∀ x : ℕ, x+G ≤ N → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x+G) :
    (∑ i, (b i+1-a i))^2 ≤ 11^r * (N*G) := by
  apply triangular _ (fun i => b i*(b i+1-a i))
  · intro i
    rw [sq]; exact Nat.mul_le_mul_right _ (by have := ha i; omega)
  · intro i
    apply (charge ha hab ord power hN hg gap i).trans
    rw [mul_assoc 4]
    exact Nat.add_le_add_left (sum_le_sum fun j _ => by gcongr; exact hN j) _

end

theorem main : H1 → H2 → type_of% @Erdos930.erdos_930 := by
  intro h₁ h₂ r hr
  obtain ⟨d,k,hd,hk⟩ := h₂ r hr
  obtain ⟨M,hM⟩ := h₁ (d^2*11^r) (by positivity)
  refine ⟨M+k+1,?_⟩
  intro a b ha ord power
  obtain ⟨i,_,hi⟩ := exists_max_image univ b ⟨⟨0,hr⟩,mem_univ _⟩
  obtain ⟨G,hg,hs,gap⟩ := hM (b i) (by have := ha i; omega)
  have v := localization (fun j => (ha j).1) (fun j => by have := ha j; omega)
    ord power (fun j => hi j (mem_univ j)) hg gap
  apply hk a b (fun j => by have := ha j; omega) ord _ power
  refine ⟨i,?_⟩
  have q : (d*(∑ j, (b j+1-a j)))^2 ≤ b i^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (d^2) v).trans (by
      nlinarith only [Nat.mul_le_mul_left (b i) hs])
  by_contra! hn
  exact (not_lt_of_ge q) (Nat.pow_lt_pow_left hn (by decide))

end OMA.R_Erdos930_erdos_930_R3
