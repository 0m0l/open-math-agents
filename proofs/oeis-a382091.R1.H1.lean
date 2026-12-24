import OMAReductions.R_oeis_a382091_R1

-- Credit: @brennanmceachran
namespace RaceCoverage
open OMA.S_oeis_a382091 Finset

noncomputable def b (k : ℕ) := (terms k).headD 0
private theorem hist (k : ℕ) : terms (k+1) = b (k+1) :: terms k := rfl
private theorem len (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hist,ih]
private theorem index (k : ℕ) : a (k+2) = b k := by
  unfold a
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse' (j := 2) (by rw [len]; omega)]
  change ((terms k)[0]?).getD 0 = (terms k).headD 0
  rw [List.headD_eq_getD, List.getD_eq_getElem?_getD]
private theorem memHist {v k : ℕ} : v ∈ terms k ↔ v=1 ∨ ∃ i ≤ k, b i = v := by
  induction k with
  | zero => simp [terms, b, eq_comm, or_comm]
  | succ k ih =>
    rw [hist, List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨i,hi,he⟩)
      · exact Or.inr ⟨_,le_rfl,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,he⟩
    · rintro (h | ⟨i,hi,he⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_eq_of_le hi with l | rfl
        · exact Or.inr (Or.inr ⟨_,by omega,he⟩)
        · exact Or.inl he.symm

private def Allowed (k : ℕ) := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    1 < Nat.gcd m (b k) ∧ cnt3 (m :: terms k) ≤ cnt1 (m :: terms k)}
private theorem greedy (k : ℕ) : b (k+1) = sInf (Allowed k) := rfl

private theorem race_safe {l : List ℕ} {m : ℕ} (hl : cnt3 l ≤ cnt1 l)
    (safe : ¬(m.Prime ∧ m % 4 = 3)) : cnt3 (m :: l) ≤ cnt1 (m :: l) := by
  by_cases good : m.Prime ∧ m % 4 = 1 <;> simp_all [cnt3,cnt1] <;> omega

private theorem spec (k : ℕ) : 2 ≤ b k ∧ cnt3 (terms k) ≤ cnt1 (terms k) ∧
    b (k+1) ∈ Allowed k := by
  have extend (i : ℕ) (hb : 2 ≤ b i) (hr : cnt3 (terms i) ≤ cnt1 (terms i)) :
      b (i+1) ∈ Allowed i := by
    let C := (range (i+1)).sup b + 2
    have big : 2 ≤ C := by dsimp [C]; omega
    let m := C * b i
    have hm : C ≤ m := Nat.le_mul_of_pos_right _ (by omega)
    have nc : ¬ m.Prime := Nat.not_prime_mul (by omega : C ≠ 1) (by omega : b i ≠ 1)
    rw [greedy]; apply Nat.sInf_mem
    refine ⟨m,by omega,?_,?_,race_safe hr (fun h => nc h.1)⟩
    · intro h
      rcases memHist.mp h with h | ⟨j,hj,he⟩
      · omega
      · have hh := le_sup (s := range (i+1)) (f := b) (mem_range.mpr (by omega : j < i+1))
        dsimp [C] at hm; omega
    · rw [Nat.gcd_eq_right (dvd_mul_left ..)]
      exact hb
  induction k with
  | zero =>
    have hb : 2 ≤ b 0 := by decide
    have hr : cnt3 (terms 0) ≤ cnt1 (terms 0) := by decide
    exact ⟨hb,hr,extend 0 hb hr⟩
  | succ k ih =>
    obtain ⟨_,_,pos,_,gc,race⟩ := ih
    have h : 2 ≤ b (k+1) := by
      have := Nat.le_of_dvd pos (Nat.gcd_dvd_left (b (k+1)) (b k)); omega
    rw [← hist] at race
    exact ⟨h,race,extend _ h race⟩

private theorem injective_b : Function.Injective b := by
  have ne {i j : ℕ} (l : i < j) : b i ≠ b j := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    intro he
    exact (spec k).2.2.2.1 (memHist.mpr (Or.inr ⟨i,by omega,he⟩))
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact (ne h eq).elim
  · exact h
  · exact (ne h eq.symm).elim

private theorem late (B : ℕ) : ∃ N, ∀ i ≥ N, B < b i :=
  Filter.eventually_atTop.mp (injective_b.nat_tendsto_atTop.eventually_gt_atTop B)

private theorem recurring {p : ℕ} (hp : p.Prime) (N : ℕ) : ∃ k ≥ N, p ∣ b k := by
  classical
  by_contra! absent
  let M := (range (N+2)).sup b + 2
  let C := p^M
  have hm : 2 ≤ M := by dsimp [M]; omega
  have hc : M < C := Nat.lt_pow_self hp.one_lt
  have early {j : ℕ} (hj : j < N+2) : b j < C := by
    have := le_sup (s := range (N+2)) (f := b) (mem_range.mpr hj)
    dsimp [M] at hc; omega
  have cap {i q : ℕ} (hi : N ≤ i) (hq : q.Prime) (dq : q ∣ b i) : b (i+1) ≤ C*q := by
    rw [greedy]
    apply Nat.sInf_le (s := Allowed i)
    have big := Nat.le_mul_of_pos_right C hq.pos
    refine ⟨by omega,?_,?_,race_safe (spec i).2.1
      (fun h => Nat.not_prime_mul (by omega : C ≠ 1) hq.ne_one h.1)⟩
    · intro h
      rcases memHist.mp h with h | ⟨j,hj,e⟩
      · omega
      · by_cases old : j < N+2
        · have := early old; omega
        · exact absent j (by omega) (e ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : M ≠ 0)) _)
    · have d := Nat.dvd_gcd (dvd_mul_left q C) dq
      exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by have := (spec i).1; omega)) d)
  have bounds (i : ℕ) {r : ℕ} (hr : r.Prime) (dr : r ∣ b i) : r ≤ C := by
    induction i generalizing r with
    | zero => exact (Nat.le_of_dvd (by decide : 0 < b 0) dr).trans (early (by omega)).le
    | succ i ih =>
      have pos : 0 < b (i+1) := by have := (spec (i+1)).1; omega
      by_cases l : i < N
      · exact (Nat.le_of_dvd pos dr).trans (early (by omega)).le
      obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by have := (spec i).2.2.2.2.1; omega :
        Nat.gcd (b (i+1)) (b i) ≠ 1)
      have dy := d.trans (Nat.gcd_dvd_right ..)
      have dx := d.trans (Nat.gcd_dvd_left ..)
      by_cases eq : r = q
      · subst r; exact ih hq dy
      have prod := ((Nat.coprime_primes hr hq).mpr eq).mul_dvd_of_dvd_of_dvd dr dx
      exact Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd pos prod).trans (cap (by omega) hq dy)) hq.pos
  obtain ⟨K,hK⟩ := late (C*C)
  let i := max K N
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by have := (spec i).1; omega : b i ≠ 1)
  have le := (cap (i := i) (le_max_right ..) hq d).trans (Nat.mul_le_mul_left C (bounds i hq d))
  exact (hK (i+1) (by dsimp [i]; omega)).not_ge le

theorem covers {m : ℕ} (pos : 0 < m) (safe : ¬(m.Prime ∧ m % 4 = 3)) :
    m = 1 ∨ ∃ i, b i = m := by
  by_contra! missing
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd missing.1
  obtain ⟨N,hN⟩ := late m
  obtain ⟨i,hi,hit⟩ := recurring hp N
  apply (hN (i+1) (by omega)).not_ge
  rw [greedy]; apply Nat.sInf_le (s := Allowed i)
  refine ⟨pos,?_,?_,race_safe (spec i).2.1 safe⟩
  · rintro mem
    rcases memHist.mp mem with h | ⟨j,_,e⟩
    · exact missing.1 h
    · exact missing.2 j e
  · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd d hit))

end RaceCoverage
open RaceCoverage OMA.S_oeis_a382091

theorem OMA.solution : OMA.R_oeis_a382091_R1.H1 := by
  have one : a 1 = 1 := rfl
  have indices (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k+2 := by
    by_cases e : n = 1
    · exact Or.inl e
    · exact Or.inr ⟨n-2,by omega⟩
  constructor
  · intro n hn
    obtain rfl | ⟨k,rfl⟩ := indices n hn
    · exact one.ge
    · rw [index]; have := (spec k).1; omega
  constructor
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases (indices i hi) with rfl | ⟨k,rfl⟩ <;>
      rcases (indices j hj) with rfl | ⟨l,rfl⟩
    · rfl
    · rw [one,index] at eq; have := (spec l).1; omega
    · rw [index,one] at eq; have := (spec k).1; omega
    · rw [index,index] at eq; have := injective_b eq; omega
  · intro m pos safe
    rcases covers pos safe with rfl | ⟨k,e⟩
    · exact ⟨1,by decide,one⟩
    · exact ⟨k+2,by omega,(index k).trans e⟩
