import OMAStatements.S_mo_404051

open OMA.S_mo_404051

namespace OMA.P_mo_404051

lemma mulH (a b c x y z : ℤ) :
    heis a b c * heis x y z = heis (a+x) (b+y) (c+z+a*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heis, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma oneH : heis 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heis, Matrix.one_apply]

def W (g : Matrix (Fin 3) (Fin 3) ℤ) (r : ℝ) : Prop :=
  ∃ l : List (Matrix (Fin 3) (Fin 3) ℤ),
    (∀ x ∈ l, x ∈ gens) ∧ l.prod = g ∧ (l.length : ℝ) ≤ r

lemma wmul {g h : Matrix (Fin 3) (Fin 3) ℤ} {r s : ℝ}
    (hg : W g r) (hh : W h s) : W (g*h) (r+s) := by
  obtain ⟨l, hl, hp, hn⟩ := hg
  obtain ⟨m, hm, hq, ho⟩ := hh
  refine ⟨l++m, ?_, by simp [hp, hq], ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · exact hm x hx
  · simp only [List.length_append, Nat.cast_add]
    linarith

lemma axisN (n : ℕ) (x y : ℤ) (hxy : x*y=0) (h : heis x y 0 ∈ gens) :
    W (heis (n*x) (n*y) 0) n := by
  induction n with
  | zero => exact ⟨[], by simp, by simp [oneH], by simp⟩
  | succ n ih =>
    have hs : W (heis x y 0) 1 := ⟨[heis x y 0], by simpa, by simp, by simp⟩
    have ht := wmul ih hs
    rw [mulH] at ht
    have hh : (↑n : ℤ)*x*y = 0 := by rw [mul_assoc, hxy, mul_zero]
    simpa [hh, Nat.cast_succ, add_mul] using ht

lemma axisX (a : ℤ) : W (heis a 0 0) |(a : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  cases a with
  | ofNat n =>
    simpa using axisN n 1 0 (by norm_num) (by simp [gens])
  | negSucc n =>
    change W (heis (Int.negSucc n) 0 0) ((n+1:ℕ):ℝ)
    simpa [Int.negSucc_eq, add_comm] using
      axisN (n+1) (-1) 0 (by norm_num) (by simp [gens])

lemma axisY (a : ℤ) : W (heis 0 a 0) |(a : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  cases a with
  | ofNat n =>
    simpa using axisN n 0 1 (by norm_num) (by simp [gens])
  | negSucc n =>
    change W (heis 0 (Int.negSucc n) 0) ((n+1:ℕ):ℝ)
    simpa [Int.negSucc_eq, add_comm] using
      axisN (n+1) 0 (-1) (by norm_num) (by simp [gens])

lemma centralMul (a b : ℤ) :
    W (heis 0 0 (a*b)) (2*(|(a : ℝ)|+|(b : ℝ)|)) := by
  have h := wmul (wmul (wmul (axisX a) (axisY b)) (axisX (-a))) (axisY (-b))
  rw [mulH, mulH, mulH] at h
  simp at h
  convert h using 1 <;> ring

lemma central (c : ℤ) : W (heis 0 0 c) (10 * Real.sqrt |(c : ℝ)|) := by
  let n := c.natAbs
  let k := n.sqrt
  let r := n-k*k
  have hk : k*k ≤ n := Nat.sqrt_le n
  have hr : r ≤ 2*k := by have := Nat.sqrt_le_add n; dsimp [r,k,n] at *; omega
  have he : k*k+r = n := by dsimp [r]; omega
  let t : ℤ := if c < 0 then -1 else 1
  have ht : |(t : ℝ)| = 1 := by dsimp [t]; split <;> norm_num
  have hc : t*(n : ℤ) = c := by
    dsimp [t,n]
    split <;> omega
  have hkn : (k : ℝ) ≤ Real.sqrt |(c : ℝ)| := by
    apply Real.le_sqrt_of_sq_le
    have hna : (n : ℝ) = |(c : ℝ)| := by dsimp [n]; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← hna]
    exact_mod_cast (show k^2 ≤ n by simpa [pow_two] using hk)
  by_cases hz : k = 0
  · have hn : n = 0 := Nat.sqrt_eq_zero.mp hz
    have hc0 : c = 0 := by omega
    rw [hc0]
    exact ⟨[], by simp, by simp [oneH], by simp⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hrr : (r : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hr
  have h := wmul (centralMul (t*k) k) (centralMul t r)
  rw [mulH] at h
  have hcc : t*(k : ℤ)*k+t*r = c := by
    rw [mul_assoc, ← mul_add, ← Nat.cast_mul, ← Nat.cast_add, he, hc]
  simp only [zero_add, mul_zero, add_zero, hcc, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), ht, one_mul] at h
  obtain ⟨l, hl, hp, hn⟩ := h
  refine ⟨l, hl, hp, ?_⟩
  linarith

lemma upper (a b c : ℤ) :
    W (heis a b c) (10*(|(a : ℝ)|+|(b : ℝ)|+Real.sqrt |(c : ℝ)|)) := by
  have h := wmul (wmul (axisY b) (axisX a)) (central c)
  rw [mulH, mulH] at h
  simp at h
  obtain ⟨l, hl, hp, hn⟩ := h
  exact ⟨l, hl, hp, by linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]⟩

lemma bounds (l : List (Matrix (Fin 3) (Fin 3) ℤ)) (hl : ∀ x ∈ l, x ∈ gens) :
    ∃ a b c : ℤ, l.prod = heis a b c ∧
      |a| ≤ (l.length : ℤ) ∧ |b| ≤ (l.length : ℤ) ∧ |c| ≤ (l.length : ℤ)^2 := by
  induction l with
  | nil => exact ⟨0,0,0,by simp [oneH],by simp,by simp,by simp⟩
  | cons g l ih =>
    obtain ⟨a,b,c,hp,ha,hb,hc⟩ := ih (by intro x hx; exact hl x (by simp [hx]))
    have hg := hl g (by simp)
    have hg' : ∃ x y : ℤ, g = heis x y 0 ∧ |x| ≤ 1 ∧ |y| ≤ 1 := by
      simp [gens] at hg
      rcases hg with h|h|h|h
      · exact ⟨1,0,h,by decide,by decide⟩
      · exact ⟨-1,0,h,by decide,by decide⟩
      · exact ⟨0,1,h,by decide,by decide⟩
      · exact ⟨0,-1,h,by decide,by decide⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := hg'
    refine ⟨x+a,y+b,c+x*b,?_,?_,?_,?_⟩
    · simp [hp,mulH]
    · simp only [List.length_cons,Nat.cast_succ]
      linarith [abs_add_le x a]
    · simp only [List.length_cons,Nat.cast_succ]
      linarith [abs_add_le y b]
    · simp only [List.length_cons,Nat.cast_succ]
      have hm : |x*b| ≤ (l.length : ℤ) := by
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg b)]
      nlinarith [abs_add_le c (x*b), show (0:ℤ) ≤ l.length by positivity]

end OMA.P_mo_404051

open OMA.P_mo_404051

theorem OMA.solution : type_of% @OMA.S_mo_404051.main := by
  refine ⟨10, by norm_num, ?_⟩
  intro a b c
  obtain ⟨l, hl, hp, hn⟩ := upper a b c
  have hm : l.length ∈ {n | ∃ m : List (Matrix (Fin 3) (Fin 3) ℤ),
    (∀ x ∈ m, x ∈ gens) ∧ m.length = n ∧ m.prod = heis a b c} := ⟨l,hl,rfl,hp⟩
  have hw : wordLength (heis a b c) ≤ l.length := csInf_le' hm
  have hmem := csInf_mem (show Set.Nonempty _ from ⟨l.length,hm⟩)
  obtain ⟨m,hm1,hm2,hm3⟩ := hmem
  obtain ⟨x,y,z,hprod,hx,hy,hz⟩ := bounds m hm1
  have he := hprod.symm.trans hm3
  have ex := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 1) he
  have ey := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 2) he
  have ez := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 2) he
  simp [heis] at ex ey ez
  subst x; subst y; subst z
  have ha : |(a : ℝ)| ≤ (m.length : ℝ) := by exact_mod_cast hx
  have hb : |(b : ℝ)| ≤ (m.length : ℝ) := by exact_mod_cast hy
  have hc : Real.sqrt |(c : ℝ)| ≤ (m.length : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast hz⟩
  change m.length = wordLength (heis a b c) at hm2
  rw [hm2] at ha hb hc
  change _ ≤ (wordLength (heis a b c) : ℝ) ∧ _
  constructor
  · linarith [show (0 : ℝ) ≤ (wordLength (heis a b c) : ℝ) by positivity]
  · exact le_trans (by exact_mod_cast hw) hn
