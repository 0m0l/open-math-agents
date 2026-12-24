import OMAStatements.S_mo_226267
import Mathlib
-- Credit: @pankajarm

namespace OMA.X226267

open OMA.S_mo_226267

theorem sumFin_eq : ∀ {n : ℕ} (f : Fin n → ℕ), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, sumFin, sumFin_eq]
    rfl

theorem term_facts (c : MultisectionCover) (i : Fin c.s) :
    c.mult i ∣ c.d ∧ c.d - c.d / c.mult i ≤
      sumFin (fun j : Fin (c.fiberSize i) => c.ramIdx i j - 1) := by
  have hsum := c.hram_sum i
  rw [sumFin_eq] at hsum
  rw [sumFin_eq]
  have hdvd : c.mult i ∣ c.d := hsum ▸ Finset.dvd_sum (fun j _ => c.hram_dvd i j)
  refine ⟨hdvd, ?_⟩
  have h1 : (∑ j, (c.ramIdx i j - 1)) + c.fiberSize i = c.d := by
    rw [← hsum]
    have : (∑ j : Fin (c.fiberSize i), (c.ramIdx i j - 1)) + ∑ _j : Fin (c.fiberSize i), 1 =
        ∑ j, c.ramIdx i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := c.hram_pos i j; omega
    simpa using this
  have h2 : c.fiberSize i * c.mult i ≤ c.d := by
    rw [← hsum]
    have : ∑ _j : Fin (c.fiberSize i), c.mult i ≤ ∑ j, c.ramIdx i j :=
      Finset.sum_le_sum fun j _ => Nat.le_of_dvd (c.hram_pos i j) (c.hram_dvd i j)
    simpa using this
  have hm := c.hmult i
  have h3 : c.fiberSize i ≤ c.d / c.mult i := (Nat.le_div_iff_mul_le (by omega)).2 h2
  omega

theorem defect_le (c : MultisectionCover) : orbifoldDefect c ≤ 2 * c.d - 2 := by
  have := c.hRH
  unfold orbifoldDefect
  rw [sumFin_eq] at this ⊢
  exact le_trans (Finset.sum_le_sum fun i _ => (term_facts c i).2) this

theorem orbifoldDefect_eq (c : MultisectionCover) :
    orbifoldDefect c = ∑ i, (c.d - c.d / c.mult i) := by
  unfold orbifoldDefect; rw [sumFin_eq]

/-- abstract per-term facts -/
theorem term_two (d m : ℕ) (hm : 2 ≤ m) (hdvd : m ∣ d) (hd : 1 ≤ d) :
    d ≤ 2 * (d - d / m) ∧ d - d / m ≤ d - 1 := by
  obtain ⟨a, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left _ (by omega)]
  have ha : 1 ≤ a := by rcases a with _ | a <;> simp_all
  constructor
  · have : 2 * a ≤ m * a := Nat.mul_le_mul_right a hm
    omega
  · have : a ≤ m * a := Nat.le_mul_of_pos_left a (by omega)
    omega

theorem s_mul_le (c : MultisectionCover) :
    c.s * c.d ≤ 2 * orbifoldDefect c ∧ orbifoldDefect c ≤ c.s * (c.d - 1) := by
  rw [orbifoldDefect_eq]
  constructor
  · rw [Finset.mul_sum]
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (term_two c.d (c.mult i) (c.hmult i) (term_facts c i).1 c.hd).1
    simpa using this
  · have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (term_two c.d (c.mult i) (c.hmult i) (term_facts c i).1 c.hd).2
    simpa using this

theorem platonic_core (m0 m1 m2 a0 a1 a2 d : ℕ) (h01 : m0 ≤ m1) (h12 : m1 ≤ m2)
    (hm0 : 2 ≤ m0) (e0 : d = m0 * a0) (e1 : d = m1 * a1) (e2 : d = m2 * a2)
    (hs : d + 2 ≤ a0 + a1 + a2) :
    IsPlatonicTriple m0 m1 m2 ∧
      (m0 = 2 ∧ m1 = 2 → 2 * m2 ≤ d) ∧
      (m0 = 2 ∧ m1 = 3 ∧ m2 = 3 → 12 ≤ d) ∧
      (m0 = 2 ∧ m1 = 3 ∧ m2 = 4 → 24 ≤ d) ∧
      (m0 = 2 ∧ m1 = 3 ∧ m2 = 5 → 60 ≤ d) := by
  have hm0' : m0 = 2 := by
    by_contra h
    have : 3 * a0 ≤ d := by rw [e0]; exact Nat.mul_le_mul_right _ (by omega)
    have : 3 * a1 ≤ d := by rw [e1]; exact Nat.mul_le_mul_right _ (by omega)
    have : 3 * a2 ≤ d := by rw [e2]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  subst hm0'
  have hm1 : m1 = 2 ∨ m1 = 3 := by
    by_contra h
    have : 4 * a1 ≤ d := by rw [e1]; exact Nat.mul_le_mul_right _ (by omega)
    have : 4 * a2 ≤ d := by rw [e2]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  rcases hm1 with rfl | rfl
  · refine ⟨Or.inl ⟨rfl, rfl, h12⟩, fun _ => ?_, fun h => by omega, fun h => by omega,
      fun h => by omega⟩
    have : 2 ≤ a2 := by omega
    rw [e2]; nlinarith
  · have hm2 : m2 = 3 ∨ m2 = 4 ∨ m2 = 5 := by
      by_contra h
      have : 6 * a2 ≤ d := by rw [e2]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    rcases hm2 with rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), fun h => by omega, fun _ => by omega,
        fun h => by omega, fun h => by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), fun h => by omega, fun h => by omega,
        fun _ => by omega, fun h => by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), fun h => by omega, fun h => by omega,
        fun h => by omega, fun _ => by omega⟩

theorem part1 (c : MultisectionCover) :
      (∀ i : Fin c.s, c.mult i ∣ c.d) ∧
      orbifoldDefect c ≤ 2 * c.d - 2 ∧
      c.d * c.s ≤ 4 * c.d - 4 ∧
      c.s ≤ 3 ∧
      (c.d = 1 → c.s = 0) ∧
      (c.d = 2 → c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 2) ∧
      (c.d = 3 → c.s ≤ 2 ∧ ∀ i : Fin c.s, c.mult i = 3) ∧
      (∀ hs : c.s = 3,
        let m0 := c.mult ⟨0, by omega⟩
        let m1 := c.mult ⟨1, by omega⟩
        let m2 := c.mult ⟨2, by omega⟩
        m0 ≤ m1 → m1 ≤ m2 →
          IsPlatonicTriple m0 m1 m2 ∧
          (m0 = 2 ∧ m1 = 2 → 2 * m2 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 3 → 12 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 4 → 24 ≤ c.d) ∧
          (m0 = 2 ∧ m1 = 3 ∧ m2 = 5 → 60 ≤ c.d)) := by
  have hdv : ∀ i : Fin c.s, c.mult i ∣ c.d := fun i => (term_facts c i).1
  have hD := defect_le c
  have hsd := s_mul_le c
  have hd := c.hd
  have hsd' : c.d * c.s ≤ 4 * c.d - 4 := by
    rw [mul_comm]; omega
  have hs3 : c.s ≤ 3 := by
    by_contra h
    have : 4 * c.d ≤ c.s * c.d := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hdv, hD, hsd', hs3, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun hs => ?_⟩
  · rw [h1] at hsd'; omega
  · refine ⟨by rw [h2] at hsd'; omega, fun i => ?_⟩
    have h := hdv i; rw [h2] at h
    have := Nat.le_of_dvd (by norm_num) h
    have := c.hmult i; omega
  · refine ⟨by rw [h3] at hsd'; omega, fun i => ?_⟩
    have h := hdv i; rw [h3] at h
    have := Nat.le_of_dvd (by norm_num) h
    have := c.hmult i
    interval_cases hm : c.mult i <;> simp_all
  · intro m0 m1 m2 h01 h12
    obtain ⟨a0, e0⟩ := hdv ⟨0, by omega⟩
    obtain ⟨a1, e1⟩ := hdv ⟨1, by omega⟩
    obtain ⟨a2, e2⟩ := hdv ⟨2, by omega⟩
    have hm0 := c.hmult ⟨0, by omega⟩
    have hm1 := c.hmult ⟨1, by omega⟩
    have hm2 := c.hmult ⟨2, by omega⟩
    have q0 : c.d / m0 = a0 := by rw [e0]; exact Nat.mul_div_cancel_left _ (by omega)
    have q1 : c.d / m1 = a1 := by rw [e1]; exact Nat.mul_div_cancel_left _ (by omega)
    have q2 : c.d / m2 = a2 := by rw [e2]; exact Nat.mul_div_cancel_left _ (by omega)
    have l0 : a0 ≤ c.d := q0 ▸ Nat.div_le_self _ _
    have l1 : a1 ≤ c.d := q1 ▸ Nat.div_le_self _ _
    have l2 : a2 ≤ c.d := q2 ▸ Nat.div_le_self _ _
    have hsum : orbifoldDefect c = (c.d - a0) + (c.d - a1) + (c.d - a2) := by
      rw [orbifoldDefect_eq]
      obtain ⟨d, hd, s, mult, hmult, fs, ri, a, b, cc, e⟩ := c
      simp only at hs
      subst hs
      simp only [Fin.sum_univ_three] at *
      rw [← q0, ← q1, ← q2]
      rfl
    exact platonic_core m0 m1 m2 a0 a1 a2 c.d h01 h12 hm0 e0 e1 e2 (by omega)

theorem exists_pos : ∀ L : List KodairaFiber, 1 ≤ sumListEuler L → ∃ F ∈ L, 1 ≤ F.euler
  | [], h => by simp [sumListEuler] at h
  | F :: rest, h => by
    by_cases hF : 1 ≤ F.euler
    · exact ⟨F, by simp, hF⟩
    · obtain ⟨G, hG, h'⟩ := exists_pos rest (by simp [sumListEuler] at h; omega)
      exact ⟨G, by simp [hG], h'⟩

theorem sum_le_count : ∀ L : List KodairaFiber, (∀ F ∈ L, F.euler ≤ 10) →
    sumListEuler L ≤ 10 * (L.filter (fun F => decide (1 ≤ F.euler))).length
  | [], _ => by simp [sumListEuler]
  | F :: rest, h => by
    have ih := sum_le_count rest (fun G hG => h G (by simp [hG]))
    have hF := h F (by simp)
    by_cases h1 : 1 ≤ F.euler
    · simp [h1, sumListEuler]; omega
    · simp [h1, sumListEuler]; omega

theorem part2 (c : MultisectionCover) (chi : Nat) (hc : 2 * c.d ≤ chi * c.d + orbifoldDefect c) :
        1 ≤ chi ∧
        (chi = 1 → 2 ≤ c.s ∧ c.s ≤ 3 ∧ 2 ≤ c.d) ∧
        (chi = 1 → (chi * c.d + orbifoldDefect c = 2 * c.d ↔ c.s = 2 ∧ ∀ i : Fin c.s, c.mult i = 2)) ∧
        (∀ L : List KodairaFiber,
          (∀ F ∈ L, F.isValid) →
          sumListEuler L = 12 * chi →
            (∃ F ∈ L, ¬ F.isSmoothMultiple ∧ 1 ≤ F.euler) ∧
            ((∀ F ∈ L, F.euler ≤ 10) → 2 ≤ (L.filter (fun F => decide (1 ≤ F.euler))).length)) := by
  have hD := defect_le c
  have hsd := s_mul_le c
  have hd := c.hd
  have hs3 := (part1 c).2.2.2.1
  have hchi : 1 ≤ chi := by
    by_contra h
    have : chi = 0 := by omega
    subst this; omega
  refine ⟨hchi, fun h1 => ?_, fun h1 => ?_, fun L _ hL => ?_⟩
  · subst h1
    refine ⟨?_, hs3, by omega⟩
    by_contra h
    have : c.s * (c.d - 1) ≤ 1 * (c.d - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · subst h1
    constructor
    · intro hE
      have hs2 : c.s = 2 := by
        have : 2 ≤ c.s := by
          by_contra h
          have : c.s * (c.d - 1) ≤ 1 * (c.d - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        by_contra h
        have : 3 * c.d ≤ c.s * c.d := Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨hs2, ?_⟩
      have hsum := orbifoldDefect_eq c
      have hdv : ∀ i : Fin c.s, c.mult i ∣ c.d := fun i => (term_facts c i).1
      have key : ∀ i : Fin c.s, c.d ≤ 2 * (c.d - c.d / c.mult i) := fun i =>
        (term_two c.d (c.mult i) (c.hmult i) (hdv i) c.hd).1
      have key2 : ∀ i : Fin c.s, c.mult i = 2 ∨ c.d < 2 * (c.d - c.d / c.mult i) := by
        intro i
        obtain ⟨a, e⟩ := hdv i
        have hm := c.hmult i
        have q : c.d / c.mult i = a := by rw [e]; exact Nat.mul_div_cancel_left _ (by omega)
        rw [q]
        rcases Nat.lt_or_ge (c.mult i) 3 with h | h
        · left; omega
        · right
          have : 3 * a ≤ c.d := by rw [e]; exact Nat.mul_le_mul_right _ h
          omega
      obtain ⟨d, hd', s, mult, hmult, fs, ri, a, b, cc, e⟩ := c
      simp only at hs2
      subst hs2
      simp only [Fin.sum_univ_two] at hsum
      intro i
      have k0 := key 0
      have k1 := key 1
      rcases key2 i with h | h
      · exact h
      · exfalso
        fin_cases i <;> simp_all <;> omega
    · rintro ⟨hs2, hm⟩
      have hsum := orbifoldDefect_eq c
      have hdv : ∀ i : Fin c.s, c.mult i ∣ c.d := fun i => (term_facts c i).1
      obtain ⟨d, hd', s, mult, hmult, fs, ri, a, b, cc, e⟩ := c
      simp only at hs2
      subst hs2
      simp only [Fin.sum_univ_two] at hsum
      have h0 := hdv 0
      simp only at hm h0
      rw [hm 0] at h0
      dsimp only at *
      rw [hsum, hm 0, hm 1]
      omega
  · have hpos : 1 ≤ sumListEuler L := by rw [hL]; omega
    obtain ⟨F, hF, h1⟩ := exists_pos L hpos
    refine ⟨⟨F, hF, ?_, h1⟩, fun h10 => ?_⟩
    · cases F <;> simp_all [KodairaFiber.isSmoothMultiple, KodairaFiber.euler]
    · have := sum_le_count L h10
      omega

/-- builder for covers with constant ramification in each fiber -/
def mkCover (d s : ℕ) (hd : 1 ≤ d) (mult fs : Fin s → ℕ) (hm : ∀ i, 2 ≤ mult i)
    (hfs : ∀ i, fs i * mult i = d)
    (hRH : ∑ i, fs i * (mult i - 1) ≤ 2 * d - 2) : MultisectionCover where
  d := d
  hd := hd
  s := s
  mult := mult
  hmult := hm
  fiberSize := fs
  ramIdx := fun i _ => mult i
  hram_pos := fun i _ => by have := hm i; omega
  hram_dvd := fun _ _ => dvd_rfl
  hram_sum := fun i => by rw [sumFin_eq]; simp [hfs i]
  hRH := by
    rw [sumFin_eq]
    simpa [sumFin_eq] using hRH

theorem part3 :
    ((∃ c : MultisectionCover, c.d = 1 ∧ c.s = 0) ∧
     (∃ c : MultisectionCover, c.d = 2 ∧ c.s = 2 ∧ orbifoldDefect c = 2 ∧ ∀ i : Fin c.s, c.mult i = 2) ∧
     (∀ m : Nat, 2 ≤ m →
       ∃ c : MultisectionCover, ∃ hs : c.s = 3,
         c.d = 2 * m ∧
         c.mult ⟨0, by omega⟩ = 2 ∧
         c.mult ⟨1, by omega⟩ = 2 ∧
         c.mult ⟨2, by omega⟩ = m) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 12 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 3) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 24 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 4) ∧
     (∃ c : MultisectionCover, ∃ hs : c.s = 3,
       c.d = 60 ∧ c.mult ⟨0, by omega⟩ = 2 ∧ c.mult ⟨1, by omega⟩ = 3 ∧ c.mult ⟨2, by omega⟩ = 5)) := by
  refine ⟨⟨mkCover 1 0 le_rfl Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      (by simp), rfl, rfl⟩,
    ⟨mkCover 2 2 (by norm_num) ![2, 2] ![1, 1] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_two]), rfl, rfl, ?_, ?_⟩,
    fun m hm => ⟨mkCover (2 * m) 3 (by omega) ![2, 2, m] ![m, m, 2]
      (fun i => by fin_cases i <;> simp [hm])
      (fun i => by fin_cases i <;> simp <;> ring)
      (by simp [Fin.sum_univ_three]; omega), rfl, rfl, rfl, rfl, rfl⟩,
    ⟨mkCover 12 3 (by norm_num) ![2, 3, 3] ![6, 4, 4] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]), rfl, rfl, rfl, rfl, rfl⟩,
    ⟨mkCover 24 3 (by norm_num) ![2, 3, 4] ![12, 8, 6] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]), rfl, rfl, rfl, rfl, rfl⟩,
    ⟨mkCover 60 3 (by norm_num) ![2, 3, 5] ![30, 20, 12] (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]), rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [orbifoldDefect_eq]; exact (Fin.sum_univ_two (fun i => 2 - 2 / (![2, 2] : Fin 2 → ℕ) i)).trans rfl
  · intro i; fin_cases i <;> rfl

theorem part4 (B : BlowupCurveData) :
      (B.arithGenus = 0 → B.selfInt ≤ -2) ∧
      (0 ≤ B.selfInt → 1 ≤ B.arithGenus) ∧
      (strictSelfInt B = 0 → 1 ≤ B.t → 1 ≤ B.selfInt) ∧
      (strictSelfInt B = -2 → strictGenus B = 0 →
        (B.t = 0 ∧ B.selfInt = -2) ∨
        ((∃ j : Fin B.t, 2 ≤ B.mult j) ∧ 2 ≤ B.selfInt ∧ 1 ≤ B.arithGenus)) := by
  have hA := B.hAdj
  have hK := B.hK_nef
  have g0 : B.arithGenus = 0 → B.selfInt ≤ -2 := fun h => by rw [h] at hA; push_cast at hA; omega
  refine ⟨g0, fun h => by omega, fun h ht => ?_, fun h1 h2 => ?_⟩
  · unfold strictSelfInt at h
    rw [sumFin_eq] at h
    have : B.mult ⟨0, ht⟩ * B.mult ⟨0, ht⟩ ≤ ∑ j, B.mult j * B.mult j :=
      Finset.single_le_sum (f := fun j => B.mult j * B.mult j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have h0 := B.hmult_pos ⟨0, ht⟩
    have : 1 ≤ B.mult ⟨0, ht⟩ * B.mult ⟨0, ht⟩ := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold strictSelfInt at h1
    unfold strictGenus at h2
    rw [sumFin_eq] at h1 h2
    by_cases ht : B.t = 0
    · left
      refine ⟨ht, ?_⟩
      have : ∑ j : Fin B.t, B.mult j * B.mult j = 0 := by
        apply Finset.sum_eq_zero; intro j; exact (ht ▸ j).elim0
      rw [this] at h1; push_cast at h1; omega
    · by_cases hall : ∃ j : Fin B.t, 2 ≤ B.mult j
      · right
        obtain ⟨j, hj⟩ := hall
        have s1 : B.mult j * B.mult j ≤ ∑ j, B.mult j * B.mult j :=
          Finset.single_le_sum (f := fun j => B.mult j * B.mult j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
        have s2 : B.mult j * (B.mult j - 1) / 2 ≤ ∑ j, B.mult j * (B.mult j - 1) / 2 :=
          Finset.single_le_sum (f := fun j => B.mult j * (B.mult j - 1) / 2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have m1 : 4 ≤ B.mult j * B.mult j := by nlinarith
        have m2 : 1 ≤ B.mult j * (B.mult j - 1) / 2 := by
          have : 2 ≤ B.mult j * (B.mult j - 1) := by
            have : 1 ≤ B.mult j - 1 := by omega
            nlinarith
          omega
        refine ⟨⟨j, hj⟩, by omega, by omega⟩
      · exfalso
        push Not at hall
        have one : ∀ j, B.mult j = 1 := fun j => by have := B.hmult_pos j; have := hall j; omega
        simp only [one] at h1 h2
        simp at h1 h2
        have := g0 (by omega)
        omega

end OMA.X226267

theorem OMA.solution : type_of% @OMA.S_mo_226267.main :=
  ⟨OMA.X226267.part1, OMA.X226267.part2, OMA.X226267.part3, OMA.X226267.part4⟩
