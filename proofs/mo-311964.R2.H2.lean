import OMAReductions.R_mo_311964_R2
import Mathlib

-- Step mo-311964.R2.H2: hypothesis H2 of reduction mo-311964.R2 (every d > 4).
-- Solution: the solved root mo-311964 (Chebyshev-like Problem for Plucker Coordinates), restricted to 4 < d.
-- Its reduction R1 has main : H1 -> H2 -> H3 -> root statement; H1, H2, H3 are the d = 5, 6, 7 cases and
-- large_no_minimizer excludes d >= 8. The d <= 4 minimizer cases of R1 are not needed here and are not vendored.
-- Vendored from fresh main 6d3511cf: reductions/mo-311964.R1.lean (blob 7aab9065de; import line removed,
-- the d <= 4 lemmas and R1.main omitted), proofs/mo-311964.R1.H1.lean (86e46a1d55), proofs/mo-311964.R1.H2.lean
-- (56c59e3691), proofs/mo-311964.R1.H3.lean (fde0904af1): import lines removed, final theorems renamed r1h1, r1h2, r1h3.


-- Credit: @IbnouT
/-! The signed objective is unbounded below for all odd sizes at least 17. Three smaller sizes suffice for the original. -/
open OMA.S_mo_311964
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem large_no_minimizer (d : ℕ) (hd : 8 ≤ d) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) :
    ¬ minimizesFarMaximum d A := by
  let walk (a : ℕ → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i v => a i-v)

  have log_bound {x : ℝ} (hx : 1/2≤x) (hX : x≤100) : |Real.log x| ≤ 100 := by
    have p : 0<x := by linarith
    have hi : x⁻¹ ≤ 2 := (inv_le_comm₀ p (by norm_num : (0:ℝ)<2)).2 (by norm_num; linarith)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos p]⟩

  have walk_abs (a : ℕ → ℝ) (n : ℕ) (h : ∀ j<n, |a j|≤100) (j : ℕ) (hj : j≤n) :
      |walk a j| ≤ (j:ℝ)*100 := by
    induction j with
    | zero => simp [walk]
    | succ i ih =>
      calc
        |walk a (i+1)| ≤ |a i| + |walk a i| := abs_sub _ _
        _ ≤ 100 + (i:ℝ)*100 := add_le_add (h i (by omega)) (ih (by omega))
        _ = _ := by push_cast; ring


  have odd_gauge (d : ℕ) (D : ℕ → ℝ)
      (bound : ∀ i<2*d+1, 1/2≤D i ∧ D i≤100) :
      ∃ c : ℕ → ℝ, (∀ i≤2*d+1, Real.exp (-200*(2*d+1:ℕ):ℝ) ≤ c i) ∧
        (∀ i<2*d+1, c i*c (i+1)*D i=1) ∧ c (2*d+1)=c 0 := by
    let n := 2*d+1
    let a (i : ℕ) := -Real.log (D i)
    have ab (i : ℕ) (hi : i<n) : |a i|≤100 := by
      simpa [a] using log_bound (bound i hi).1 (bound i hi).2
    let z (i : ℕ) := walk a i + (-1:ℝ)^i * (walk a n/2)
    refine ⟨fun i => Real.exp (z i),?_,?_,?_⟩
    · intro i hi
      apply Real.exp_le_exp.mpr
      have e := walk_abs a n ab i hi
      have f := walk_abs a n ab n le_rfl
      have term : |(-1:ℝ)^i*(walk a n/2)| ≤ (n:ℝ)*100/2 := by
        rw [abs_mul,abs_pow]; norm_num; rw [abs_div]; norm_num
        linarith
      have zlb := (abs_le.mp term).1
      have wlb := (abs_le.mp e).1
      have num : (i:ℝ)≤(n:ℝ) := by exact_mod_cast hi
      change -200*(n:ℝ) ≤ walk a i + (-1:ℝ)^i*(walk a n/2)
      linarith
    · intro i hi
      have h : z i+z (i+1)=a i := by dsimp [z,walk]; rw [pow_succ]; ring
      rw [←Real.exp_add,h,show a i = -Real.log (D i) from rfl,Real.exp_neg,
        Real.exp_log (show 0<D i by linarith [(bound i hi).1])]
      exact inv_mul_cancel₀ (by linarith [(bound i hi).1])
    · change Real.exp (z n) = Real.exp (z 0)
      apply congrArg Real.exp
      have odd : (-1:ℝ)^n = -1 := by simp [n,pow_succ,pow_mul]
      simp [z,walk,odd]; ring


  let Pattern (d : ℕ) (g : ℕ → Fin 5) (s : ℕ → ℤ) : Prop :=
    g 0 = 0 ∧ g (2*d) = 4 ∧ s 0 + s (2*d) = 0 ∧
    (∀ i : Fin (2*d),
      (g (i.val+1)=g i.val ∧ (1:ℤ) ≤ s i.val+s (i.val+1)) ∨
      ((g (i.val+1)).val=(g i.val).val+1 ∧ s i.val+s (i.val+1)=0)) ∧
    (∀ i j : Fin (2*d+1), j.val=i.val+d ∨ j.val=i.val+d+1 →
      ((g j.val).val=(g i.val).val+2 ∨ (g j.val).val=(g i.val).val+3) ∧ (1:ℤ) ≤ s i.val+s j.val)
  let sector (n i : ℕ) : Fin 5 :=
    if 5*i < n then 0 else if 5*i < 2*n then 1 else if 5*i < 3*n then 2
    else if 5*i < 4*n then 3 else 4

  have sector_spec {n i : ℕ} (hi : i<n) :
      (sector n i).val*n  ≤  5*i ∧ 5*i < ((sector n i).val+1)*n := by
    unfold sector; split_ifs <;> simp <;> omega

  let offset (n i : ℕ) := 5*i-(sector n i).val*n
  let weight (n i : ℕ) : ℤ := if offset n i<5 ∨ n ≤ offset n i+5 then 0 else 1

  have offset_spec {n i : ℕ} (hi : i<n) :
      5*i=(sector n i).val*n+offset n i ∧ offset n i<n := by
    have ⟨a,b⟩ := sector_spec hi
    rw [Nat.add_mul] at b
    unfold offset; omega

  have next_sector {n i : ℕ} (hn : 26 ≤ n) (hi : i+1<n) :
      (sector n (i+1)).val=(sector n i).val ∨ (sector n (i+1)).val=(sector n i).val+1 := by
    have ⟨a,b⟩ := sector_spec (show i<n by omega)
    have ⟨c,e⟩ := sector_spec hi
    by_cases lo : (sector n (i+1)).val < (sector n i).val
    · have z := Nat.mul_le_mul_right n (show (sector n (i+1)).val+1  ≤  (sector n i).val by omega)
      omega
    by_cases up : (sector n i).val+2  ≤  (sector n (i+1)).val
    · have z := Nat.mul_le_mul_right n up
      rw [Nat.add_mul] at b z
      omega
    omega

  have far_sector {d i j : ℕ} (hd : 13 ≤ d) (hi : i<2*d+1) (hj : j<2*d+1)
      (sep : j=i+d ∨ j=i+d+1) :
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+2 ∨
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+3 := by
    let n := 2*d+1
    change (sector n j).val=(sector n i).val+2 ∨ (sector n j).val=(sector n i).val+3
    have ⟨a,b⟩ := sector_spec (show i<n from hi)
    have ⟨c,e⟩ := sector_spec (show j<n from hj)
    by_cases low : (sector n j).val  ≤  (sector n i).val+1
    · have z := Nat.mul_le_mul_right n (show (sector n j).val+1  ≤  (sector n i).val+2 by omega)
      rw [Nat.add_mul (sector n i).val] at z
      dsimp [n] at *; omega
    by_cases high : (sector n i).val+4  ≤  (sector n j).val
    · have z := Nat.mul_le_mul_right n high
      rw [Nat.add_mul] at z b
      dsimp [n] at *; omega
    omega

  have large_pattern (d : ℕ) (hd : 13 ≤ d) : Pattern d (sector (2*d+1)) (weight (2*d+1)) := by
    let n := 2*d+1
    have h0 : sector n 0=0 := by simp [sector,n]
    have hlast : sector n (2*d)=4 := by unfold sector; dsimp [n]; split_ifs <;> first | rfl | omega
    refine ⟨h0,hlast,?_,?_,?_⟩
    · change weight n 0 + weight n (2*d) = 0
      simp [weight,offset,h0,hlast,n,show 2*d+1  ≤  5*(2*d)-4*(2*d+1)+5 by omega]
    · intro i
      change (sector n (i.val+1)=sector n i.val ∧ _) ∨ ((sector n (i.val+1)).val=_ ∧ _)
      have hi : i.val+1<n := by dsimp [n]; omega
      have ⟨a,b⟩ := offset_spec hi
      have ⟨c,e⟩ := offset_spec (show i.val<n by omega)
      rcases next_sector (show 26 ≤ n by dsimp [n]; omega) hi with same|next
      · left; refine ⟨Fin.ext same,?_⟩
        rw [same] at a
        change (1:ℤ) ≤ weight n i.val+weight n (i.val+1)
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · right; refine ⟨next,?_⟩
        rw [next,Nat.add_mul] at a
        change weight n i.val+weight n (i.val+1)=0
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
    · intro i j h; have sep := far_sector hd i.isLt j.isLt h
      refine ⟨sep,?_⟩
      have ⟨a,b⟩ := offset_spec (show i.val<n from i.isLt)
      have ⟨c,e⟩ := offset_spec (show j.val<n from j.isLt)
      change (sector n j.val).val=_ ∨ (sector n j.val).val=_ at sep
      change (1:ℤ) ≤ weight n i.val+weight n j.val
      rcases sep with h2|h3
      · rw [h2,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · rw [h3,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
  let g17 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4 ] : Fin 17 → Fin 5) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  let s17 (i : ℕ) : ℤ := (![ 2, 2, 0, 0, 2, 2, -2, 3, 3, -1, 1, 1, 1, -1, 3, 3, -2 ] : Fin 17 → ℤ) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  have cert17 : Pattern 8 g17 s17 := by dsimp only [Pattern,g17,s17]; decide
  let g19 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4 ] : Fin 19 → Fin 5) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  let s19 (i : ℕ) : ℤ := (![ 1, 1, 1, -1, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, -1, 1, 1, 2, -1 ] : Fin 19 → ℤ) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  have cert19 : Pattern 9 g19 s19 := by dsimp only [Pattern,g19,s19]; decide
  let g21 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 21 → Fin 5) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  let s21 (i : ℕ) : ℤ := (![ 0, 2, 2, -1, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 2, 0, 0, 1, 1, 1, 0 ] : Fin 21 → ℤ) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  have cert21 : Pattern 10 g21 s21 := by dsimp only [Pattern,g21,s21]; decide
  let g23 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 23 → Fin 5) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  let s23 (i : ℕ) : ℤ := (![ 0, 2, 2, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 23 → ℤ) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  have cert23 : Pattern 11 g23 s23 := by dsimp only [Pattern,g23,s23]; decide
  let g25 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 25 → Fin 5) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  let s25 (i : ℕ) : ℤ := (![ 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 25 → ℤ) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  have cert25 : Pattern 12 g25 s25 := by dsimp only [Pattern,g25,s25]; decide
  have patterns (d : ℕ) (hd : 8 ≤ d) : ∃ g s, Pattern d g s := by
    by_cases big : 13≤d
    · exact ⟨_,_,large_pattern d big⟩
    push Not at big
    interval_cases d
    · exact ⟨_,_,cert17⟩
    · exact ⟨_,_,cert19⟩
    · exact ⟨_,_,cert21⟩
    · exact ⟨_,_,cert23⟩
    · exact ⟨_,_,cert25⟩
  let xdir : Fin 5 → ℝ := ![1,-1,-2,2,1]
  let ydir : Fin 5 → ℝ := ![0,3,-1,-1,3]
  let area (a b : Fin 5) (u v : ℝ) : ℝ :=
    xdir a * (ydir b+xdir b*v) - xdir b * (ydir a+xdir a*u)
  have diagonal_area (a : Fin 5) (u v : ℝ) : area a a u v = (xdir a)^2*(v-u) := by unfold area; ring
  have xbound (a : Fin 5) : 1 ≤ (xdir a)^2 ∧ (xdir a)^2 ≤ 100 := by
    fin_cases a <;> norm_num [xdir,Matrix.cons_val]
  have neighbor_area {a b : Fin 5} (h : b.val=a.val+1 ∨ a=0 ∧ b=4) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : 1/2 ≤ area a b u v ∧ area a b u v ≤ 100 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have distant_area {a b : Fin 5} (h : b.val=a.val+2 ∨ b.val=a.val+3) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : area a b u v ≤  -(1/2) := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> linarith [hu.1,hu.2,hv.1,hv.2]

  let increment (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    if g (i+1)=g i then (R^(s i+s (i+1)))⁻¹ else 0
  let height (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    ∑ j∈Finset.range i, increment R g s j
  have height_succ (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :
      height R g s (i+1)-height R g s i=increment R g s i := by simp [height,Finset.sum_range_succ]
  have exponent_lb {R : ℝ} (hR : 1 ≤ R) (a : ℤ) (ha : 1 ≤ a) : R ≤ R^a := by
    lift a to ℕ using (by omega : 0  ≤  a)
    rw [zpow_natCast]
    simpa using pow_le_pow_right₀ hR (show 1 ≤ a by omega)

  have height_bound {R : ℝ} (hR : 1 ≤ R) {g : ℕ → Fin 5} {s : ℕ → ℤ} (i n : ℕ)
      (size : 32*(n:ℝ) ≤ R) (hi : i ≤ n)
      (h : ∀ k < i, g (k+1)=g k → (1:ℤ) ≤ s k+s (k+1)) :
      0 ≤ height R g s i ∧ height R g s i  ≤  1/32 := by
    have rp : 0<R := by linarith
    have bd (j : ℕ) (hj : j < i) : 0 ≤ increment R g s j ∧ increment R g s j ≤ R⁻¹ := by
      unfold increment; split_ifs with eq
      · exact ⟨(inv_pos.mpr (zpow_pos rp _)).le, inv_anti₀ rp (exponent_lb hR _ (h j hj eq))⟩
      · exact ⟨le_rfl,(inv_pos.mpr rp).le⟩
    constructor
    · exact Finset.sum_nonneg fun j hj => (bd j (Finset.mem_range.mp hj)).1
    · have t := Finset.sum_le_sum (s := Finset.range i) (g := fun _ => R⁻¹)
          fun j hj => (bd j (Finset.mem_range.mp hj)).2
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
      have e : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      have c : (i:ℝ)/R  ≤  1/32 := (div_le_iff₀ rp).2 (by linarith)
      exact t.trans (by simpa only [div_eq_mul_inv] using c)

  have chord_cases {n k : ℕ} (hk : 0<k) (hkn : k<n) {p : Fin n × Fin n} (hp : p∈chordPairs n k) :
      p.1.val<p.2.val ∧ (p.2.val=p.1.val+k ∨ p.2.val+k=p.1.val+n) := by
    obtain ⟨lt,pm⟩ := (Finset.mem_filter.mp hp).2
    have lt' : p.1.val<p.2.val := lt
    have dx := Int.emod_eq_of_lt (show 0 ≤ (p.2.val:ℤ)-p.1.val by omega)
      (show (p.2.val:ℤ)-p.1.val<(n:ℤ) by omega)
    have pos := Int.emod_eq_of_lt (show (0:ℤ) ≤ k by omega) (show (k:ℤ)<n by omega)
    have neg : (-(k:ℤ)) % n = (n:ℤ)-k := by
      have z := Int.add_emod_right (-(k:ℤ)) (n:ℤ)
      rw [←z,Int.emod_eq_of_lt (by omega) (by omega)]; omega
    refine ⟨lt',?_⟩
    rcases pm with h|h <;> unfold Int.ModEq at h
    · rw [dx,pos] at h; omega
    · rw [dx,neg] at h; omega


  have escape {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ} (P : Pattern d g s)
      (K : ℝ) : ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
          ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < K := by
    let n := 2*d+1
    let q : ℝ := Real.exp (-200*(n:ℝ))
    have qp : 0<q := Real.exp_pos _
    let R : ℝ := max (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    have size := le_max_left (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    change _ ≤ R at size
    have rn : 32*(n:ℝ) ≤ R := by linarith
    have hr : 1 ≤ R := by
      have : (0:ℝ) ≤ n := by positivity
      linarith
    have rp : 0<R := by linarith
    have big : 2*(|K|+1) ≤ R*(q*q) := (div_le_iff₀ (mul_pos qp qp)).1 (le_max_right _ _)
    let y := height R g s
    have bound (i : ℕ) (hi : i<n) : 0≤y i ∧ y i≤1/32 := by
      apply height_bound hr i n rn hi.le
      intro k hk same
      rcases P.2.2.2.1 ⟨k,by dsimp [n] at hi; omega⟩ with H | H
      · exact H.2
      · have h := H.1
        simp only at h
        rw [same] at h; omega
    let raw (i j : ℕ) := R^(s i+s j)*area (g i) (g j) (y i) (y j)
    let D (i : ℕ) := if i=2*d then raw 0 (2*d) else raw i (i+1)
    have bounds (i : ℕ) (hi : i<2*d+1) : 1/2 ≤ D i ∧ D i ≤ 100 := by
      by_cases last : i=2*d
      · subst i
        simp only [D,if_pos rfl,raw,P.2.2.1,zpow_zero,one_mul]
        exact neighbor_area (Or.inr ⟨P.1,P.2.1⟩) (bound 0 (by dsimp [n]; omega)) (bound (2*d) hi)
      · have hj : i<2*d := by omega
        simp only [D,if_neg last,raw]
        rcases P.2.2.2.1 ⟨i,hj⟩ with H | H
        · obtain ⟨same,large⟩ := H
          change g (i+1)=g i at same
          have dy : y (i+1)-y i=(R^(s i+s (i+1)))⁻¹ := by
            simpa [increment,same,y] using height_succ R g s i
          rw [same,diagonal_area,dy,mul_left_comm, mul_inv_cancel₀ (zpow_pos rp _).ne',mul_one]
          have h := xbound (g i)
          exact ⟨by linarith [h.1],h.2⟩
        · obtain ⟨next,zero⟩ := H
          change s i+s (i+1)=0 at zero
          rw [zero,zpow_zero,one_mul]
          exact neighbor_area (Or.inl next) (bound i hi) (bound (i+1) (by dsimp [n]; omega))
    obtain ⟨c,cb,edge,close⟩ := odd_gauge d D bounds
    let scale (i : ℕ) := c i * R^(s i)
    let A : Matrix (Fin 2) (Fin n) ℝ := fun k i =>
      if k=0 then scale i.val*xdir (g i.val)
      else scale i.val*(ydir (g i.val)+xdir (g i.val)*y i.val)
    have formula (i j : Fin n) :
        pluckerCoordinate A (i,j) = c i.val*c j.val*raw i.val j.val := by
      simp only [pluckerCoordinate,A,if_pos rfl, show (1:Fin 2)≠0 by decide,if_false,scale,raw,
        zpow_add₀ rp.ne',area]
      ring
    refine ⟨A,?_,?_⟩
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (by decide : 0<1) (show 1<n by dsimp [n]; omega) hp
      change j.val=i.val+1 ∨ j.val+1=i.val+n at alt
      rw [formula]
      rcases alt with adjacent|wrap
      · have less : i.val<2*d := by have := j.isLt; dsimp [n] at *; omega
        have eq := edge i.val (by omega)
        simpa only [adjacent,D,if_neg (show i.val≠2*d by omega)] using eq
      · have il : i.val=0 := by have := j.isLt; omega
        have jl : j.val=2*d := by dsimp [n] at wrap; omega
        have eq := edge (2*d) (by omega)
        rw [close,show D (2*d)=raw 0 (2*d) by simp [D]] at eq
        rw [il,jl,mul_comm (c 0)]; exact eq
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (show 0<d by omega) (show d<n by dsimp [n]; omega) hp
      have se : j.val=i.val+d ∨ j.val=i.val+d+1 := by
        change j.val=i.val+d ∨ j.val+d=i.val+n at alt; dsimp [n] at alt; omega
      have ⟨gap,high⟩ := P.2.2.2.2 i j se
      have neg := distant_area gap (bound i.val i.isLt) (bound j.val j.isLt)
      have powlb := exponent_lb hr _ high
      have ci := cb i.val i.isLt.le
      have cj := cb j.val j.isLt.le
      change q≤c i.val at ci
      change q≤c j.val at cj
      have mult := mul_le_mul ci cj qp.le (qp.trans_le ci).le
      have all := mul_le_mul mult powlb rp.le (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le)
      have last := mul_le_mul_of_nonneg_left neg
        (mul_nonneg (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le) (zpow_pos rp (s i.val+s j.val)).le)
      rw [formula]; dsimp only [raw]; rw [←mul_assoc]
      nlinarith [neg_abs_le K]
      
  have no_minimizer_of_pattern {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ}
      (P : Pattern d g s) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) : ¬ minimizesFarMaximum d A := by
    rintro ⟨_,e,he,least⟩
    obtain ⟨B,norm,below⟩ := escape hd P e
    obtain ⟨u,hu,_⟩ := he.1
    obtain ⟨v,hv,mx⟩ := Finset.exists_max_image (chordPairs (2*d+1) d) (pluckerCoordinate B) ⟨u,hu⟩
    have maxB : IsGreatest (farValues d B) (pluckerCoordinate B v) := by
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact mx w hw
    exact (below v hv).not_ge (least B norm _ maxB)


  have large_unbounded (d : ℕ) (hd : 8 ≤ d) (B : ℝ) :
      ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
         ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < B := by
    obtain ⟨_,_,h⟩ := patterns d hd
    exact escape (by omega) h B
  obtain ⟨_,_,h⟩ := patterns d hd
  exact no_minimizer_of_pattern (by omega) h A

namespace OMA.R_mo_311964_R1
open OMA.S_mo_311964

def H1 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 11) ℝ, minimizesFarMaximum 5 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 11 5, pluckerCoordinate A p = δ

def H2 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 13) ℝ, minimizesFarMaximum 6 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 13 6, pluckerCoordinate A p = δ

def H3 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 15) ℝ, minimizesFarMaximum 7 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 15 7, pluckerCoordinate A p = δ

end OMA.R_mo_311964_R1


/-!
# Proof of mo-311964.R1.H1

We prove rigidity of far-maximum minimizers in dimension `n = 11` (`d = 5`).
Using the explicit regular 11-star matrix parameterized by the root `T ∈ (6/5, 5/4)` of
`T^5 + 3*T^4 - 3*T^3 - 4*T^2 + T + 1 = 0`, any minimizer `A` satisfies
`det (w i) (w (i+2)) = 1` and `t i := det (w i) (w (i+1)) ≥ T` in star coordinates
`w : Fin 11 → ℝ × ℝ`. Setting `p i = -det (w i) (w (i+3))` and `u i = -det (w i) (w (i+5))`,
Plucker identities yield `p i * t (i+1) = t i * t (i+2) - 1`, `u i > 0`,
`p i * p (i+2) + u i * t (i+2) = 1`, and `u (i+3) * u (i+6) = p i + p (i+3) * p (i+8)`.
Eliminating `u` and summing logarithms over `Fin 11` via elementary `Real.log` tangent bounds
forces `∑ log (p i / p0) ≤ 0`, while `∏ p i = ∏ (t (i+2) - (t i)⁻¹) ≥ p0^11` gives the reverse
inequality with equality if and only if every `t i = T`.
-/

namespace OMA.P_mo_311964_R1_H1

open OMA.S_mo_311964

private def det2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

private lemma det2_quad (a b c d : ℝ × ℝ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  unfold det2; ring

private lemma det2_flip (a b : ℝ × ℝ) : det2 a b = -det2 b a := by
  unfold det2; ring

private lemma log_weighted_am_gm {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : α + β = 1)
    (hA : 0 < A) (hB : 0 < B) :
    α * Real.log A + β * Real.log B ≤ Real.log (α * A + β * B) := by
  set S := α * A + β * B
  have hS : 0 < S := by positivity
  have hA' := Real.log_le_sub_one_of_pos (div_pos hA hS)
  have hB' := Real.log_le_sub_one_of_pos (div_pos hB hS)
  rw [Real.log_div hA.ne' hS.ne'] at hA'
  rw [Real.log_div hB.ne' hS.ne'] at hB'
  have hmulA := mul_le_mul_of_nonneg_left hA' hα.le
  have hmulB := mul_le_mul_of_nonneg_left hB' hβ.le
  have hcomb : α * (A / S - 1) + β * (B / S - 1) = 0 := by
    have : α * (A / S) + β * (B / S) = (α * A + β * B) / S := by ring
    rw [show α * (A / S - 1) + β * (B / S - 1) = (α * (A / S) + β * (B / S)) - (α + β) by ring,
      this, h1, div_self hS.ne', sub_self]
  have hlin : α * (Real.log A - Real.log S) + β * (Real.log B - Real.log S) =
      α * Real.log A + β * Real.log B - Real.log S := by
    linear_combination -Real.log S * h1
  linarith

private lemma log_one_sub_le {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hz0 : 0 < z) (hcz : c * z < 1) :
    Real.log (1 - c * z) ≤ Real.log (1 - c) - (c / (1 - c)) * Real.log z := by
  have h1c : 0 < 1 - c := by linarith
  have h1cz : 0 < 1 - c * z := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos h1cz h1c)
  rw [Real.log_div h1cz.ne' h1c.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hz0
  have hfrac : (1 - c * z) / (1 - c) - 1 = -(c / (1 - c)) * (z - 1) := by
    field_simp [h1c.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left h2 (div_pos hc0 h1c).le
  linarith

private lemma rigidity11 (T : ℝ) (hT1 : 6 / 5 ≤ T) (hT2 : T ≤ 5 / 4)
    (root : T ^ 5 + 3 * T ^ 4 - 3 * T ^ 3 - 4 * T ^ 2 + T + 1 = 0)
    (w : Fin 11 → ℝ × ℝ) (near : ∀ i : Fin 11, det2 (w i) (w (i + 2)) = 1)
    (lower : ∀ i : Fin 11, T ≤ det2 (w i) (w (i + 1))) :
    ∀ i : Fin 11, det2 (w i) (w (i + 1)) = T := by
  have hTpos : 0 < T := by linarith
  let t (i : Fin 11) : ℝ := det2 (w i) (w (i + 1))
  let p (i : Fin 11) : ℝ := -det2 (w i) (w (i + 3))
  let q (i : Fin 11) : ℝ := -det2 (w i) (w (i + 4))
  let u (i : Fin 11) : ℝ := -det2 (w i) (w (i + 5))
  have ht_ge (i : Fin 11) : T ≤ t i := lower i
  have ht_pos (i : Fin 11) : 0 < t i := lt_of_lt_of_le hTpos (ht_ge i)
  have hP1 (i : Fin 11) : p i * t (i + 1) = t i * t (i + 2) - 1 := by
    have e := det2_quad (w i) (w (i + 1)) (w (i + 2)) (w (i + 3))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 1)) (w (i + 3)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 1)
    have h3 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w (i + 1)) (w (i + 2)) = t (i + 1) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 3)) * t (i + 1) = det2 (w i) (w (i + 1)) * t (i + 2) - 1
    linarith
  have hp_pos (i : Fin 11) : 0 < p i := by
    have h1 := hP1 i
    have hprod : 1 < t i * t (i + 2) := by nlinarith [ht_ge i, ht_ge (i + 2)]
    nlinarith [ht_pos (i + 1)]
  have hP2 (i : Fin 11) : q i * t (i + 2) = t (i + 3) + p i := by
    have e := det2_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 4))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 2)) (w (i + 4)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 2)
    have h3 : det2 (w (i + 3)) (w (i + 4)) = t (i + 3) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 4)) * t (i + 2) = t (i + 3) + -det2 (w i) (w (i + 3))
    linarith
  have hq_pos (i : Fin 11) : 0 < q i := by
    have h1 := hP2 i
    nlinarith [ht_pos (i + 2), ht_pos (i + 3), hp_pos i]
  have hP3 (i : Fin 11) : q i * t (i + 5) = u i + u (i + 6) * t (i + 4) := by
    have e := det2_quad (w i) (w (i + 4)) (w (i + 5)) (w (i + 6))
    have h1 : det2 (w (i + 4)) (w (i + 6)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 4)
    have h2 : det2 (w (i + 5)) (w (i + 6)) = t (i + 5) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h3 : det2 (w (i + 4)) (w (i + 5)) = t (i + 4) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det2 (w i) (w (i + 6)) = u (i + 6) := by
      dsimp [u]
      have hwrap : i + 6 + 5 = i := by omega
      rw [hwrap, det2_flip]
    rw [h1, h2, h3, h4] at e
    change -det2 (w i) (w (i + 4)) * t (i + 5) = -det2 (w i) (w (i + 5)) + u (i + 6) * t (i + 4)
    linarith
  have hP4 (i : Fin 11) : u (i + 3) * u (i + 6) = p i + p (i + 3) * p (i + 8) := by
    have e := det2_quad (w i) (w (i + 3)) (w (i + 6)) (w (i + 8))
    have h1 : det2 (w (i + 6)) (w (i + 8)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 6)
    have h2 : det2 (w i) (w (i + 6)) = u (i + 6) := by
      dsimp [u]
      have hwrap : i + 6 + 5 = i := by omega
      rw [hwrap, det2_flip]
    have h3 : det2 (w (i + 3)) (w (i + 8)) = -u (i + 3) := by
      dsimp [u]; simp only [add_assoc, Fin.reduceAdd]; ring
    have h4 : det2 (w i) (w (i + 8)) = p (i + 8) := by
      dsimp [p]
      have hwrap : i + 8 + 3 = i := by omega
      rw [hwrap, det2_flip]
    have h5 : det2 (w (i + 3)) (w (i + 6)) = -p (i + 3) := by
      dsimp [p]; simp only [add_assoc, Fin.reduceAdd]; ring
    rw [h1, h2, h3, h4, h5] at e
    change u (i + 3) * u (i + 6) = -det2 (w i) (w (i + 3)) + p (i + 3) * p (i + 8)
    linarith
  have hu_pos (i : Fin 11) : 0 < u i := by
    have hstep (j : Fin 11) : 0 < u j * u (j + 3) := by
      have h := hP4 (j - 3)
      have h1 : j - 3 + 3 = j := sub_add_cancel j 3
      have h2 : j - 3 + 6 = j + 3 := by
        have h6 : (6 : Fin 11) = 3 + 3 := by decide
        rw [h6, ← add_assoc, sub_add_cancel]
      rw [h1, h2] at h
      have hpos : 0 < p (j - 3) + p j * p (j - 3 + 8) := by
        have := hp_pos (j - 3); have := hp_pos j; have := hp_pos (j - 3 + 8); positivity
      linarith
    have hsame_neg (j : Fin 11) : u j < 0 → u (j + 3) < 0 := fun hj => by
      have := hstep j; nlinarith
    have hne (j : Fin 11) : u j ≠ 0 := by
      intro h0; have := hstep j; rw [h0, zero_mul] at this; linarith
    by_contra hnot
    have hneg_i : u i < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hne i)
    have hneg_iter : ∀ k : ℕ, u ((fun x : Fin 11 => x + 3)^[k] i) < 0 := by
      intro k
      induction k with
      | zero => simpa using hneg_i
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hsame_neg _ ih
    have hneg_all : ∀ j : Fin 11, u j < 0 := by
      intro j
      fin_cases i <;> fin_cases j <;>
        first
        | exact hneg_iter 0 | exact hneg_iter 1 | exact hneg_iter 2
        | exact hneg_iter 3 | exact hneg_iter 4 | exact hneg_iter 5
        | exact hneg_iter 6 | exact hneg_iter 7 | exact hneg_iter 8
        | exact hneg_iter 9 | exact hneg_iter 10
    have h3 := hP3 0
    simp only [zero_add] at h3
    have hposL : 0 < q 0 * t 5 := mul_pos (hq_pos 0) (ht_pos 5)
    have hnegR : u 0 + u 6 * t 4 < 0 := by nlinarith [ht_pos 4, hneg_all 0, hneg_all 6]
    linarith
  have hP5 (i : Fin 11) : p i * p (i + 2) + u i * t (i + 2) = 1 := by
    have e := det2_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 5))
    have h1 : det2 (w i) (w (i + 2)) = 1 := near i
    have h2 : det2 (w (i + 3)) (w (i + 5)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 3)
    have h3 : det2 (w (i + 2)) (w (i + 5)) = -p (i + 2) := by
      dsimp [p]; simp only [add_assoc, Fin.reduceAdd]; ring
    have h4 : det2 (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    change (-det2 (w i) (w (i + 3))) * p (i + 2) + (-det2 (w i) (w (i + 5))) * t (i + 2) = 1
    linarith
  have hpp_lt (i : Fin 11) : p i * p (i + 2) < 1 := by
    have := hP5 i; nlinarith [hu_pos i, ht_pos (i + 2)]
  have hu_le (i : Fin 11) : u i ≤ (1 - p i * p (i + 2)) / T := by
    rw [le_div_iff₀ hTpos]
    have h1 := hP5 i
    have h2 := mul_le_mul_of_nonneg_left (ht_ge (i + 2)) (hu_pos i).le
    linarith
  have hmain_ineq (i : Fin 11) :
      T ^ 2 * (p i + p (i + 3) * p (i + 8)) ≤
        (1 - p (i + 3) * p (i + 5)) * (1 - p (i + 6) * p (i + 8)) := by
    have h3 := hu_le (i + 3)
    have h6 := hu_le (i + 6)
    have h3' : u (i + 3) * T ≤ 1 - p (i + 3) * p (i + 5) := by
      have := (le_div_iff₀ hTpos).mp h3
      simpa only [add_assoc, Fin.reduceAdd] using this
    have h6' : u (i + 6) * T ≤ 1 - p (i + 6) * p (i + 8) := by
      have := (le_div_iff₀ hTpos).mp h6
      simpa only [add_assoc, Fin.reduceAdd] using this
    have hpp3 : p (i + 3) * p (i + 5) < 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using hpp_lt (i + 3)
    have hmul := mul_le_mul h3' h6' (mul_pos (hu_pos (i + 6)) hTpos).le (by linarith)
    have heq := hP4 i
    nlinarith
  set p0 : ℝ := (T ^ 2 - 1) / T
  have hp0_pos : 0 < p0 := by
    dsimp [p0]; apply div_pos (by nlinarith) hTpos
  have hp0_lt1 : p0 < 1 := by
    dsimp [p0]; rw [div_lt_one hTpos]; nlinarith
  have hp0_sq_lt1 : p0 ^ 2 < 1 := by nlinarith
  have hp0_id : T ^ 2 * (p0 + p0 ^ 2) = (1 - p0 ^ 2) ^ 2 := by
    dsimp [p0]
    field_simp [hTpos.ne']
    linear_combination (T ^ 2 + T - 1) * root
  let y (i : Fin 11) : ℝ := p i / p0
  have hy_pos (i : Fin 11) : 0 < y i := div_pos (hp_pos i) hp0_pos
  have hp_eq (i : Fin 11) : p i = p0 * y i := by
    dsimp [y]; field_simp [hp0_pos.ne']
  -- Lower bound: ∑ log (y i) ≥ 0, with equality iff ∀ i, t i = T
  have hlog_y_lower (i : Fin 11) :
      Real.log (t i) + Real.log p0 ≤ Real.log (p i) + Real.log (t (i + 1)) := by
    have hEq : p i * t (i + 1) = t i * (t (i + 2) - (t i)⁻¹) := by
      rw [hP1 i]; field_simp [(ht_pos i).ne']
    have hsub : p0 ≤ t (i + 2) - (t i)⁻¹ := by
      have hinv : (t i)⁻¹ ≤ T⁻¹ := (inv_le_inv₀ (ht_pos i) hTpos).mpr (ht_ge i)
      have hp0_alt : p0 = T - T⁻¹ := by dsimp [p0]; field_simp [hTpos.ne']
      linarith [ht_ge (i + 2)]
    have hmul : t i * p0 ≤ p i * t (i + 1) := by
      rw [hEq]; exact mul_le_mul_of_nonneg_left hsub (ht_pos i).le
    have hlog := Real.log_le_log (mul_pos (ht_pos i) hp0_pos) hmul
    rw [Real.log_mul (ht_pos i).ne' hp0_pos.ne', Real.log_mul (hp_pos i).ne' (ht_pos (i + 1)).ne'] at hlog
    linarith
  have hsum_shift (f : Fin 11 → ℝ) (k : Fin 11) : ∑ i : Fin 11, f (i + k) = ∑ i : Fin 11, f i := by
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
  have hsum_log_y_nonneg : 0 ≤ ∑ i : Fin 11, Real.log (y i) := by
    have h1 : ∑ i : Fin 11, (Real.log (t i) + Real.log p0) ≤
        ∑ i : Fin 11, (Real.log (p i) + Real.log (t (i + 1))) :=
      Finset.sum_le_sum fun i _ => hlog_y_lower i
    simp only [Finset.sum_add_distrib] at h1
    rw [hsum_shift (fun i => Real.log (t i)) 1] at h1
    have hy_sum : ∑ i : Fin 11, Real.log (y i) =
        ∑ i : Fin 11, Real.log (p i) - ∑ _i : Fin 11, Real.log p0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [y]; exact Real.log_div (hp_pos i).ne' hp0_pos.ne'
    linarith
  -- Upper bound on ∑ log (y i) via log of hmain_ineq
  set α : ℝ := 1 / (1 + p0)
  set β : ℝ := p0 / (1 + p0)
  have hα : 0 < α := div_pos one_pos (by linarith)
  have hβ : 0 < β := div_pos hp0_pos (by linarith)
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [show (1 + p0 : ℝ) ≠ 0 by linarith]
  have hpointwise (i : Fin 11) :
      Real.log (T ^ 2 * (p0 + p0 ^ 2)) + α * Real.log (y i) +
        β * (Real.log (y (i + 3)) + Real.log (y (i + 8))) ≤
      2 * Real.log (1 - p0 ^ 2) -
        (p0 ^ 2 / (1 - p0 ^ 2)) *
          (Real.log (y (i + 3)) + Real.log (y (i + 5)) +
           Real.log (y (i + 6)) + Real.log (y (i + 8))) := by
    have hLpos : 0 < T ^ 2 * (p i + p (i + 3) * p (i + 8)) := by
      have := hp_pos i; have := hp_pos (i + 3); have := hp_pos (i + 8); positivity
    have hR1 : 0 < 1 - p (i + 3) * p (i + 5) := by
      have := hpp_lt (i + 3); simpa only [add_assoc, Fin.reduceAdd] using sub_pos.mpr this
    have hR2 : 0 < 1 - p (i + 6) * p (i + 8) := by
      have := hpp_lt (i + 6); simpa only [add_assoc, Fin.reduceAdd] using sub_pos.mpr this
    have hlog_main := Real.log_le_log hLpos (hmain_ineq i)
    rw [Real.log_mul hR1.ne' hR2.ne'] at hlog_main
    have hLHS_eq : T ^ 2 * (p i + p (i + 3) * p (i + 8)) =
        (T ^ 2 * (p0 + p0 ^ 2)) * (α * y i + β * (y (i + 3) * y (i + 8))) := by
      rw [hp_eq i, hp_eq (i + 3), hp_eq (i + 8)]
      dsimp [α, β]
      field_simp [show (1 + p0 : ℝ) ≠ 0 by linarith]
    rw [hLHS_eq, Real.log_mul (by positivity) (by
      have := hy_pos i; have := hy_pos (i + 3); have := hy_pos (i + 8); positivity)] at hlog_main
    have hamgm := log_weighted_am_gm hα hβ hαβ (hy_pos i) (mul_pos (hy_pos (i + 3)) (hy_pos (i + 8)))
    rw [Real.log_mul (hy_pos (i + 3)).ne' (hy_pos (i + 8)).ne'] at hamgm
    have hR1_eq : 1 - p (i + 3) * p (i + 5) = 1 - p0 ^ 2 * (y (i + 3) * y (i + 5)) := by
      rw [hp_eq (i + 3), hp_eq (i + 5)]; ring
    have hR2_eq : 1 - p (i + 6) * p (i + 8) = 1 - p0 ^ 2 * (y (i + 6) * y (i + 8)) := by
      rw [hp_eq (i + 6), hp_eq (i + 8)]; ring
    have hR1_le := log_one_sub_le (sq_pos_of_pos hp0_pos) hp0_sq_lt1
      (mul_pos (hy_pos (i + 3)) (hy_pos (i + 5))) (by linarith [hR1_eq])
    have hR2_le := log_one_sub_le (sq_pos_of_pos hp0_pos) hp0_sq_lt1
      (mul_pos (hy_pos (i + 6)) (hy_pos (i + 8))) (by linarith [hR2_eq])
    rw [← hR1_eq, Real.log_mul (hy_pos (i + 3)).ne' (hy_pos (i + 5)).ne'] at hR1_le
    rw [← hR2_eq, Real.log_mul (hy_pos (i + 6)).ne' (hy_pos (i + 8)).ne'] at hR2_le
    linarith
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpointwise i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_pt
  rw [hsum_shift (fun i => Real.log (y i)) 3, hsum_shift (fun i => Real.log (y i)) 8,
    hsum_shift (fun i => Real.log (y i)) 5, hsum_shift (fun i => Real.log (y i)) 6] at hsum_pt
  have hconst_eq : Real.log (T ^ 2 * (p0 + p0 ^ 2)) = 2 * Real.log (1 - p0 ^ 2) := by
    rw [hp0_id, Real.log_pow]; push_cast; ring
  rw [hconst_eq] at hsum_pt
  have hcoeff_pos : 0 < α + 2 * β + 4 * (p0 ^ 2 / (1 - p0 ^ 2)) := by
    have h1p : 0 < 1 - p0 ^ 2 := by linarith
    have hsq : 0 < p0 ^ 2 := sq_pos_of_pos hp0_pos
    positivity
  have hsum_zero : ∑ i : Fin 11, Real.log (y i) = 0 := by nlinarith
  -- Equality in every term of hlog_y_lower forces t i = T
  have heq_all : ∀ i : Fin 11, Real.log (t i) + Real.log p0 = Real.log (p i) + Real.log (t (i + 1)) := by
    have hsum_eq : ∑ i : Fin 11, (Real.log (p i) + Real.log (t (i + 1)) - (Real.log (t i) + Real.log p0)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsum_shift (fun i => Real.log (t i)) 1]
      have hy_sum : ∑ i : Fin 11, Real.log (y i) =
          ∑ i : Fin 11, Real.log (p i) - ∑ _i : Fin 11, Real.log p0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y]; exact Real.log_div (hp_pos i).ne' hp0_pos.ne'
      linarith
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hlog_y_lower j))).mp
      hsum_eq i (Finset.mem_univ i)
    linarith
  intro i
  have heqi := heq_all i
  have hmul_eq : t i * p0 = p i * t (i + 1) := by
    apply Real.log_injOn_pos (mul_pos (ht_pos i) hp0_pos) (mul_pos (hp_pos i) (ht_pos (i + 1)))
    rw [Real.log_mul (ht_pos i).ne' hp0_pos.ne', Real.log_mul (hp_pos i).ne' (ht_pos (i + 1)).ne']
    linarith
  have hEq : p i * t (i + 1) = t i * (t (i + 2) - (t i)⁻¹) := by
    rw [hP1 i]; field_simp [(ht_pos i).ne']
  rw [hEq] at hmul_eq
  have hsub_eq : p0 = t (i + 2) - (t i)⁻¹ := mul_left_cancel₀ (ht_pos i).ne' hmul_eq
  have hinv : (t i)⁻¹ ≤ T⁻¹ := (inv_le_inv₀ (ht_pos i) hTpos).mpr (ht_ge i)
  have hp0_alt : p0 = T - T⁻¹ := by dsimp [p0]; field_simp [hTpos.ne']
  have hinv_eq : (t i)⁻¹ = T⁻¹ := by linarith [ht_ge (i + 2)]
  exact inv_injective hinv_eq

private lemma chord_cases {n k : ℕ} (hk : 0 < k) (hkn : k < n) {p : Fin n × Fin n}
    (hp : p ∈ chordPairs n k) :
    p.1.val < p.2.val ∧ (p.2.val = p.1.val + k ∨ p.2.val + k = p.1.val + n) := by
  obtain ⟨lt, pm⟩ := (Finset.mem_filter.mp hp).2
  have lt' : p.1.val < p.2.val := lt
  have dx := Int.emod_eq_of_lt (show (0 : ℤ) ≤ (p.2.val : ℤ) - p.1.val by omega)
    (show (p.2.val : ℤ) - p.1.val < (n : ℤ) by omega)
  have pos := Int.emod_eq_of_lt (show (0 : ℤ) ≤ k by omega) (show (k : ℤ) < n by omega)
  have neg : (-(k : ℤ)) % n = (n : ℤ) - k := by
    have z := Int.add_emod_right (-(k : ℤ)) (n : ℤ)
    rw [← z, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  refine ⟨lt', ?_⟩
  rcases pm with h | h <;> unfold Int.ModEq at h
  · rw [dx, pos] at h; omega
  · rw [dx, neg] at h; omega

private lemma near_list11 :
    chordPairs 11 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (0, 10)} := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    have ⟨hlt, hcase⟩ := chord_cases (by omega) (by omega) hp
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

private lemma far_list11 :
    chordPairs 11 5 = {(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)} := by
  ext ⟨a, b⟩
  constructor
  · intro hp
    have ⟨hlt, hcase⟩ := chord_cases (by omega) (by omega) hp
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide

private def regular11 (t : ℝ) : Matrix (Fin 2) (Fin 11) ℝ :=
  ![![1, -t^4 - 2*t^3 + 6*t^2 + t - 4, 3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6,
      -3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4, t^4 + 3*t^3 - 3*t^2 - 4*t + 1, 0,
      -t^4 - 3*t^3 + 3*t^2 + 4*t - 1, 3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4,
      -3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6, t^4 + 2*t^3 - 6*t^2 - t + 4, -1],
    ![0, 1, -t^4 - 2*t^3 + 6*t^2 + t - 3, 2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3,
      -t^4 - 3*t^3 + 3*t^2 + 3*t - 1, -t, -t, -t^4 - 3*t^3 + 3*t^2 + 3*t - 1,
      2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3, -t^4 - 2*t^3 + 6*t^2 + t - 3, 1]]

private lemma regular11_near (t : ℝ) (root : t^5 + 3*t^4 - 3*t^3 - 4*t^2 + t + 1 = 0) :
    nearNormalized (regular11 t) := by
  intro ij h
  rw [near_list11] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * (1) - (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (0) = 1; ring
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (1) = 1
    linear_combination (t^3 + t^2 - 8*t + 5) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = 1
    linear_combination (3*t^3 + 6*t^2 - 13*t + 5) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = 1
    linear_combination (t^3 + 3*t^2 - 3*t) * root
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (-t) - (0) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = 1
    linear_combination (-1) * root
  · change (0) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (-t) = 1
    linear_combination (-1) * root
  · change (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (-t) = 1
    linear_combination (t^3 + 3*t^2 - 3*t) * root
  · change (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = 1
    linear_combination (3*t^3 + 6*t^2 - 13*t + 5) * root
  · change (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = 1
    linear_combination (t^3 + t^2 - 8*t + 5) * root
  · change (t^4 + 2*t^3 - 6*t^2 - t + 4) * (1) - (-1) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = 1; ring
  · change (1) * (1) - (-1) * (0) = 1; ring

private lemma regular11_far (t : ℝ) (root : t^5 + 3*t^4 - 3*t^3 - 4*t^2 + t + 1 = 0)
    (ij : Fin 11 × Fin 11) (h : ij ∈ chordPairs 11 5) :
    pluckerCoordinate (regular11 t) ij = -t := by
  rw [far_list11] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (1) * (-t) - (0) * (0) = -t; ring
  · change (0) * (1) - (-1) * (-t) = -t; ring
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (1) - (-1) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = -t; ring
  · change (t^4 + 3*t^3 - 3*t^2 - 4*t + 1) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) = -t
    linear_combination (1) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) -
      (t^4 + 2*t^3 - 6*t^2 - t + 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = -t
    linear_combination (t^3 + 2*t^2 - 6*t) * root
  · change (-3*t^4 - 8*t^3 + 11*t^2 + 6*t - 4) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) = -t
    linear_combination (-2*t^2 - 5*t + 6) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (2*t^4 + 5*t^3 - 8*t^2 - 3*t + 3) -
      (-3*t^4 - 7*t^3 + 14*t^2 + 4*t - 6) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = -t
    linear_combination (3*t^3 + 7*t^2 - 11*t) * root
  · change (3*t^4 + 7*t^3 - 14*t^2 - 4*t + 6) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (-t^4 - 2*t^3 + 6*t^2 + t - 3) = -t
    linear_combination (-2*t^2 - 5*t + 6) * root
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t^4 - 3*t^3 + 3*t^2 + 3*t - 1) -
      (3*t^4 + 8*t^3 - 11*t^2 - 6*t + 4) * (1) = -t
    linear_combination (t^3 + 2*t^2 - 6*t) * root
  · change (-t^4 - 2*t^3 + 6*t^2 + t - 4) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (1) = -t
    linear_combination (1) * root
  · change (1) * (-t) - (-t^4 - 3*t^3 + 3*t^2 + 4*t - 1) * (0) = -t; ring

private def col11 (A : Matrix (Fin 2) (Fin 11) ℝ) (j : Fin 11) : ℝ × ℝ := (A 0 j, A 1 j)

private def star11 (A : Matrix (Fin 2) (Fin 11) ℝ) : Fin 11 → ℝ × ℝ :=
  ![col11 A 0, -col11 A 5, col11 A 10, col11 A 4, -col11 A 9, -col11 A 3,
    col11 A 8, col11 A 2, -col11 A 7, -col11 A 1, col11 A 6]

private def opposite11 : Fin 11 → Fin 11 × Fin 11 :=
  ![(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)]

private lemma star11_near (A : Matrix (Fin 2) (Fin 11) ℝ) (ha : nearNormalized A) :
    ∀ i : Fin 11, det2 (star11 A i) (star11 A (i + 2)) = 1 := by
  intro i
  fin_cases i
  · have e := ha (0, 10) (by rw [near_list11]; simp)
    change (A 0 0) * (A 1 10) - (A 1 0) * (A 0 10) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (4, 5) (by rw [near_list11]; simp)
    change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (9, 10) (by rw [near_list11]; simp)
    change (A 0 10) * -(A 1 9) - (A 1 10) * -(A 0 9) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (3, 4) (by rw [near_list11]; simp)
    change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (8, 9) (by rw [near_list11]; simp)
    change -(A 0 9) * (A 1 8) - -(A 1 9) * (A 0 8) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (2, 3) (by rw [near_list11]; simp)
    change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (7, 8) (by rw [near_list11]; simp)
    change (A 0 8) * -(A 1 7) - (A 1 8) * -(A 0 7) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (1, 2) (by rw [near_list11]; simp)
    change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (6, 7) (by rw [near_list11]; simp)
    change -(A 0 7) * (A 1 6) - -(A 1 7) * (A 0 6) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (0, 1) (by rw [near_list11]; simp)
    change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
    dsimp [pluckerCoordinate] at e; linarith
  · have e := ha (5, 6) (by rw [near_list11]; simp)
    change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
    dsimp [pluckerCoordinate] at e; linarith

private lemma star11_far (A : Matrix (Fin 2) (Fin 11) ℝ) (i : Fin 11) :
    det2 (star11 A i) (star11 A (i + 1)) = -pluckerCoordinate A (opposite11 i) := by
  fin_cases i
  · change (A 0 0) * -(A 1 5) - (A 1 0) * -(A 0 5) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0); ring
  · change -(A 0 5) * (A 1 10) - -(A 1 5) * (A 0 10) = -(A 0 5 * A 1 10 - A 0 10 * A 1 5); ring
  · change (A 0 10) * (A 1 4) - (A 1 10) * (A 0 4) = -(A 0 4 * A 1 10 - A 0 10 * A 1 4); ring
  · change (A 0 4) * -(A 1 9) - (A 1 4) * -(A 0 9) = -(A 0 4 * A 1 9 - A 0 9 * A 1 4); ring
  · change -(A 0 9) * -(A 1 3) - -(A 1 9) * -(A 0 3) = -(A 0 3 * A 1 9 - A 0 9 * A 1 3); ring
  · change -(A 0 3) * (A 1 8) - -(A 1 3) * (A 0 8) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3); ring
  · change (A 0 8) * (A 1 2) - (A 1 8) * (A 0 2) = -(A 0 2 * A 1 8 - A 0 8 * A 1 2); ring
  · change (A 0 2) * -(A 1 7) - (A 1 2) * -(A 0 7) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2); ring
  · change -(A 0 7) * -(A 1 1) - -(A 1 7) * -(A 0 1) = -(A 0 1 * A 1 7 - A 0 7 * A 1 1); ring
  · change -(A 0 1) * (A 1 6) - -(A 1 1) * (A 0 6) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1); ring
  · change (A 0 6) * (A 1 0) - (A 1 6) * (A 0 0) = -(A 0 0 * A 1 6 - A 0 6 * A 1 0); ring

private lemma far11_mem (i : Fin 11) : opposite11 i ∈ chordPairs 11 5 := by
  rw [far_list11]; fin_cases i <;> simp [opposite11]

private lemma far11_covers (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 5) :
    ∃ i : Fin 11, opposite11 i = p := by
  rw [far_list11] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩

end OMA.P_mo_311964_R1_H1

theorem r1h1 : OMA.R_mo_311964_R1.H1 := by
  open OMA.S_mo_311964 OMA.P_mo_311964_R1_H1 in
  intro A ha
  let f : ℝ → ℝ := fun t => t ^ 5 + 3 * t ^ 4 - 3 * t ^ 3 - 4 * t ^ 2 + t + 1
  obtain ⟨T, hT, root⟩ := intermediate_value_Icc (show (6 / 5 : ℝ) ≤ 5 / 4 by norm_num)
    (f := f) (by dsimp [f]; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (f (6 / 5)) (f (5 / 4)) by norm_num [f])
  change T ^ 5 + 3 * T ^ 4 - 3 * T ^ 3 - 4 * T ^ 2 + T + 1 = 0 at root
  obtain ⟨hn, e, he, hmin⟩ := ha
  have reg : IsGreatest (farValues 5 (regular11 T)) (-T) := by
    constructor
    · exact ⟨opposite11 0, far11_mem 0, regular11_far T root _ (far11_mem 0)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (regular11_far T root p hp).le
  have best := hmin (regular11 T) (regular11_near T root) (-T) reg
  have lower (i : Fin 11) : T ≤ det2 (star11 A i) (star11 A (i + 1)) := by
    rw [star11_far]
    have le := he.2 (show pluckerCoordinate A (opposite11 i) ∈ farValues 5 A from
      ⟨opposite11 i, far11_mem i, rfl⟩)
    linarith
  have same := rigidity11 T hT.1 hT.2 root (star11 A) (star11_near A hn) lower
  refine ⟨-T, ?_⟩
  intro ij mem
  obtain ⟨i, rfl⟩ := far11_covers ij mem
  linarith [same i, star11_far A i]


/-!
# Rigidity of Far-Maximum Minimizers for `n = 13`

We prove `OMA.R_mo_311964_R1.H2`: every `2 × 13` real matrix `A` minimizing the maximum
far (`d = 6`) Plücker coordinate subject to `nearNormalized A` has all far Plücker coordinates
equal.

Using the regular `13`-gon star matrix with angle step `3π / 13`, the optimal far value is
`-T` where `T = sin (5π / 13) / sin (3π / 13)`. Ordering the columns in step-`7` star order
gives periodic invariants `t_i ≥ T`, `p_i > 0`, and `u_i` satisfying
`p_i t_{i+1} = t_i t_{i+2} - 1`, `p_i p_{i+2} + u_i t_{i+2} = 1`, and
`p_{i+2} p_{i+10} = u_{i+5} + u_i u_{i+10}`. Expressing `u_i` and `u_{i+10}` in rescaled
coordinates `X_i = (t_i / t_{i+1}) p_{i+2}` and `Y_i = (t_{i+1} / t_i) p_{i+10}` yields a
bilinear lower bound on `p_{i+2} p_{i+10} - u_i u_{i+10} - (u_i + u_{i+10}) / 2` in terms of
`K * log (p_{i+2} p_{i+10} / p_0^2)`, proved via the four bilinear rectangle corners and
`Real.log_le_sub_one_of_pos`. Summing over `Fin 13` forces `∏ p_i ≤ p_0^13`, while
`p_i t_{i+1} = t_i t_{i+2} - 1` gives `∏ p_i ≥ p_0^13` with equality iff `t_i = T` for all `i`.
-/

namespace OMA.P_mo_311964_R1_H2

open OMA.S_mo_311964 Finset

private def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private lemma det2_anticomm (a b : ℝ × ℝ) : det2 a b = -det2 b a := by
  unfold det2; ring

private lemma det2_neg_left (a b : ℝ × ℝ) : det2 (-a.1, -a.2) b = -det2 a b := by
  unfold det2; ring

private lemma det2_neg_right (a b : ℝ × ℝ) : det2 a (-b.1, -b.2) = -det2 a b := by
  unfold det2; ring

private lemma det2_plucker (a b c d : ℝ × ℝ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  unfold det2; ring

private lemma chord_cases {n k : ℕ} (hk : 0 < k) (hkn : k < n) {p : Fin n × Fin n}
    (hp : p ∈ chordPairs n k) :
    p.1.val < p.2.val ∧ (p.2.val = p.1.val + k ∨ p.2.val + k = p.1.val + n) := by
  unfold chordPairs at hp
  simp only [mem_filter, mem_univ, true_and] at hp
  rcases hp with ⟨hlt, hmod⟩
  refine ⟨hlt, ?_⟩
  have h1 : (p.1.val : ℤ) < n := by exact_mod_cast p.1.isLt
  have h2 : (p.2.val : ℤ) < n := by exact_mod_cast p.2.isLt
  have hlt' : (p.1.val : ℤ) < p.2.val := by exact_mod_cast hlt
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hkn' : (k : ℤ) < n := by exact_mod_cast hkn
  rcases hmod with hpos | hneg
  · rw [Int.modEq_iff_dvd] at hpos
    obtain ⟨m, hm⟩ := hpos
    have hm0 : m = 0 := by nlinarith
    subst hm0
    left; omega
  · rw [Int.modEq_iff_dvd] at hneg
    obtain ⟨m, hm⟩ := hneg
    have hm1 : m = -1 := by nlinarith
    subst hm1
    right; omega

private lemma mem_chordPairs_iff {n k : ℕ} (hk : 0 < k) (hkn : k < n) (i j : Fin n) :
    (i, j) ∈ chordPairs n k ↔
      i.val < j.val ∧ (j.val = i.val + k ∨ j.val + k = i.val + n) := by
  constructor
  · exact chord_cases hk hkn
  · rintro ⟨hlt, hcase⟩
    unfold chordPairs
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hlt, ?_⟩
    rcases hcase with h1 | h2
    · left
      rw [Int.modEq_iff_dvd]
      exact ⟨0, by omega⟩
    · right
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by omega⟩

private noncomputable def T13 : ℝ :=
  Real.sin (5 * Real.pi / 13) / Real.sin (3 * Real.pi / 13)

private lemma sin_3pi_13_pos : 0 < Real.sin (3 * Real.pi / 13) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma T13_gt_one : 1 < T13 := by
  unfold T13
  rw [one_lt_div sin_3pi_13_pos]
  apply Real.strictMonoOn_sin
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

private noncomputable def reg13 : Matrix (Fin 2) (Fin 13) ℝ := fun r j =>
  let θ := (j.val : ℝ) * (3 * Real.pi / 13)
  let s := Real.sqrt (Real.sin (3 * Real.pi / 13))
  if r = 0 then Real.cos θ / s else Real.sin θ / s

private lemma plucker_reg13 (i j : Fin 13) :
    pluckerCoordinate reg13 (i, j) =
      Real.sin (((j.val : ℝ) - (i.val : ℝ)) * (3 * Real.pi / 13)) / Real.sin (3 * Real.pi / 13) := by
  dsimp only [pluckerCoordinate, reg13]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [show ((j.val : ℝ) - (i.val : ℝ)) * (3 * Real.pi / 13) =
      (j.val : ℝ) * (3 * Real.pi / 13) - (i.val : ℝ) * (3 * Real.pi / 13) by ring,
    Real.sin_sub, div_mul_div_comm, div_mul_div_comm, ← sub_div,
    Real.mul_self_sqrt sin_3pi_13_pos.le]
  ring

private lemma reg13_near : nearNormalized reg13 := by
  intro ⟨i, j⟩ hp
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 1) (by decide : 1 < 13) hp
  dsimp only at hlt hcase
  rw [plucker_reg13]
  rcases hcase with h1 | h2
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 1 := by exact_mod_cast (show (j.val : ℤ) - i.val = 1 by omega)
    rw [hd, one_mul, div_self sin_3pi_13_pos.ne']
  · have hi : i.val < 13 := i.isLt
    have hj : j.val < 13 := j.isLt
    have hd : (j.val : ℝ) - (i.val : ℝ) = 12 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 12 by omega)
    rw [hd]
    have hsin : Real.sin (12 * (3 * Real.pi / 13)) = Real.sin (3 * Real.pi / 13) := by
      have heq : 12 * (3 * Real.pi / 13) = (Real.pi - 3 * Real.pi / 13) + 2 * Real.pi := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_pi_sub]
    rw [hsin, div_self sin_3pi_13_pos.ne']

private lemma reg13_far (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 6) :
    pluckerCoordinate reg13 p = -T13 := by
  rcases p with ⟨i, j⟩
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 6) (by decide : 6 < 13) hp
  dsimp only at hlt hcase
  rw [plucker_reg13]
  unfold T13
  rcases hcase with h1 | h2
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 6 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 6 by omega)
    rw [hd]
    have hsin : Real.sin (6 * (3 * Real.pi / 13)) = -Real.sin (5 * Real.pi / 13) := by
      have heq : 6 * (3 * Real.pi / 13) = 5 * Real.pi / 13 + Real.pi := by ring
      rw [heq, Real.sin_add_pi]
    rw [hsin, neg_div]
  · have hd : (j.val : ℝ) - (i.val : ℝ) = 7 := by
      exact_mod_cast (show (j.val : ℤ) - i.val = 7 by omega)
    rw [hd]
    have hsin : Real.sin (7 * (3 * Real.pi / 13)) = -Real.sin (5 * Real.pi / 13) := by
      have heq : 7 * (3 * Real.pi / 13) = -(5 * Real.pi / 13) + 2 * Real.pi := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_neg]
    rw [hsin, neg_div]

private lemma reg13_greatest : IsGreatest (farValues 6 reg13) (-T13) := by
  constructor
  · exact ⟨(0, 6), by decide, reg13_far (0, 6) (by decide)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (reg13_far p hp).le

private def wVec (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) : ℝ × ℝ :=
  let s : ℝ := if (k / 13) % 2 = 0 then 1 else -1
  let j : Fin 13 := ⟨k % 13, Nat.mod_lt _ (by decide)⟩
  (s * A 0 j, s * A 1 j)

private lemma wVec_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) :
    wVec A (k + 13) = (-(wVec A k).1, -(wVec A k).2) := by
  unfold wVec
  have hmod : (k + 13) % 13 = k % 13 := Nat.add_mod_right k 13
  have hdiv : (k + 13) / 13 = k / 13 + 1 := Nat.add_div_right k (by decide)
  simp only [hmod, hdiv]
  by_cases h : (k / 13) % 2 = 0
  · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (k / 13 + 1) % 2 = 0 := by omega
    simp [h, h']

private lemma wVec_add_mul_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (k m : ℕ) :
    wVec A (k + 13 * m) =
      if m % 2 = 0 then wVec A k else (-(wVec A k).1, -(wVec A k).2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + 13 * (m + 1) = (k + 13 * m) + 13 by omega, wVec_add_13, ih]
    by_cases h : m % 2 = 0
    · have h' : (m + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (m + 1) % 2 = 0 := by omega
      simp [h, h']

private lemma det2_wVec_succ (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (k : ℕ) :
    det2 (wVec A k) (wVec A (k + 1)) = 1 := by
  dsimp only [wVec, det2]
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases h12 : k % 13 < 12
  · have hmod : (k + 1) % 13 = k % 13 + 1 := by omega
    have hdiv : (k + 1) / 13 = k / 13 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
    have hp : (⟨k % 13, hlt⟩, ⟨(k + 1) % 13, Nat.mod_lt _ (by decide)⟩) ∈ chordPairs 13 1 := by
      rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    have hpl := hnear _ hp
    dsimp only [pluckerCoordinate] at hpl
    simp only [hdiv]
    calc
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
          ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 1) % 13, _⟩) -
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
          ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 1) % 13, _⟩)
          = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
              (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
            (A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 1) % 13, _⟩ -
              A 0 ⟨(k + 1) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩) := by ring
      _ = 1 * 1 := by rw [hs, hpl]
      _ = 1 := one_mul 1
  · have heq12 : k % 13 = 12 := by omega
    have hmod : (k + 1) % 13 = 0 := by omega
    have hdiv : (k + 1) / 13 = k / 13 + 1 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
      by_cases h : (k / 13) % 2 = 0
      · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (k / 13 + 1) % 2 = 0 := by omega
        simp [h, h']
    have hp : (⟨(k + 1) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 13, hlt⟩) ∈ chordPairs 13 1 := by
      rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    have hpl := hnear _ hp
    dsimp only [pluckerCoordinate] at hpl
    simp only [hdiv]
    calc
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
          ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 1) % 13, _⟩) -
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
          ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 1) % 13, _⟩)
          = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
              (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
            (A 0 ⟨(k + 1) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩ -
              A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 1) % 13, _⟩) := by ring
      _ = -(-1) * 1 := by rw [hs, hpl]
      _ = 1 := by ring

private lemma det2_wVec_add7 (A : Matrix (Fin 2) (Fin 13) ℝ) (k : ℕ) :
    ∃ p ∈ chordPairs 13 6, det2 (wVec A k) (wVec A (k + 7)) = pluckerCoordinate A p := by
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases h5 : k % 13 ≤ 5
  · have hmod : (k + 7) % 13 = k % 13 + 7 := by omega
    have hdiv : (k + 7) / 13 = k / 13 := by omega
    refine ⟨(⟨k % 13, hlt⟩, ⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩), ?_, ?_⟩
    · rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    · dsimp only [wVec, det2, pluckerCoordinate]
      have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
      simp only [hdiv]
      calc
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
            ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
            ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
            = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
                (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
              (A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 7) % 13, _⟩ -
                A 0 ⟨(k + 7) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩) := by ring
        _ = _ := by rw [hs, one_mul]
  · have hmod : (k + 7) % 13 = k % 13 - 6 := by omega
    have hdiv : (k + 7) / 13 = k / 13 + 1 := by omega
    refine ⟨(⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩, ⟨k % 13, hlt⟩), ?_, ?_⟩
    · rw [mem_chordPairs_iff (by decide) (by decide)]
      exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
    · dsimp only [wVec, det2, pluckerCoordinate]
      have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
          (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
        by_cases h : (k / 13) % 2 = 0
        · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
          simp [h, h']
        · have h' : (k / 13 + 1) % 2 = 0 := by omega
          simp [h, h']
      simp only [hdiv]
      calc
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, hlt⟩ *
            ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
          (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, hlt⟩ *
            ((if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
            = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
                (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
              (A 0 ⟨(k + 7) % 13, _⟩ * A 1 ⟨k % 13, hlt⟩ -
                A 0 ⟨k % 13, hlt⟩ * A 1 ⟨(k + 7) % 13, _⟩) := by ring
        _ = _ := by rw [hs]; ring

private lemma plucker_far_eq_det2_wVec (A : Matrix (Fin 2) (Fin 13) ℝ) (p : Fin 13 × Fin 13)
    (hp : p ∈ chordPairs 13 6) :
    ∃ i : Fin 13, pluckerCoordinate A p = det2 (wVec A (7 * i.val)) (wVec A (7 * i.val + 7)) := by
  rcases p with ⟨a, b⟩
  obtain ⟨hlt, hcase⟩ := chord_cases (by decide : 0 < 6) (by decide : 6 < 13) hp
  dsimp only at hlt hcase
  have hex : ∃ i : Fin 13, (7 * i.val) % 13 = if b.val = a.val + 6 then b.val else a.val := by
    let target : ℕ := if b.val = a.val + 6 then b.val else a.val
    have hlt_t : target < 13 := by
      dsimp only [target]; split_ifs <;> [exact b.isLt; exact a.isLt]
    refine ⟨⟨(2 * target) % 13, Nat.mod_lt _ (by decide)⟩, ?_⟩
    dsimp only [target]
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  let k := 7 * i.val
  have hk_mod : k % 13 = if b.val = a.val + 6 then b.val else a.val := hi
  dsimp only [wVec, det2, pluckerCoordinate]
  rcases hcase with h6 | h7
  · have hk : k % 13 = b.val := by rw [hk_mod, if_pos h6]
    have hb6 : 6 ≤ b.val := by omega
    have hmod7 : (k + 7) % 13 = a.val := by omega
    have hdiv7 : (k + 7) / 13 = k / 13 + 1 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1) = -1 := by
      by_cases h : (k / 13) % 2 = 0
      · have h' : (k / 13 + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (k / 13 + 1) % 2 = 0 := by omega
        simp [h, h']
    have ha_fin : (⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = a := Fin.ext hmod7
    have hb_fin : (⟨k % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = b := Fin.ext hk
    change A 0 a * A 1 b - A 0 b * A 1 a =
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
    rw [ha_fin, hb_fin, hdiv7]
    calc
      A 0 a * A 1 b - A 0 b * A 1 a
          = -(-1) * (A 0 a * A 1 b - A 0 b * A 1 a) := by ring
      _ = -((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
            (if (k / 13 + 1) % 2 = 0 then (1 : ℝ) else -1)) *
          (A 0 a * A 1 b - A 0 b * A 1 a) := by rw [hs]
      _ = _ := by ring
  · have hne : b.val ≠ a.val + 6 := by omega
    have hk : k % 13 = a.val := by rw [hk_mod, if_neg hne]
    have ha5 : a.val ≤ 5 := by omega
    have hmod7 : (k + 7) % 13 = b.val := by omega
    have hdiv7 : (k + 7) / 13 = k / 13 := by omega
    have hs : (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
        (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
    have ha_fin : (⟨k % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = a := Fin.ext hk
    have hb_fin : (⟨(k + 7) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = b := Fin.ext hmod7
    change A 0 a * A 1 b - A 0 b * A 1 a =
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨(k + 7) % 13, _⟩) -
      (if (k / 13) % 2 = 0 then (1 : ℝ) else -1) * A 1 ⟨k % 13, _⟩ *
        ((if (k + 7) / 13 % 2 = 0 then (1 : ℝ) else -1) * A 0 ⟨(k + 7) % 13, _⟩)
    rw [ha_fin, hb_fin, hdiv7]
    calc
      A 0 a * A 1 b - A 0 b * A 1 a
          = 1 * (A 0 a * A 1 b - A 0 b * A 1 a) := by ring
      _ = ((if (k / 13) % 2 = 0 then (1 : ℝ) else -1) *
            (if (k / 13) % 2 = 0 then (1 : ℝ) else -1)) *
          (A 0 a * A 1 b - A 0 b * A 1 a) := by rw [hs]
      _ = _ := by ring

private def yVec (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ × ℝ := wVec A (7 * i)

private lemma yVec_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    yVec A (i + 13) = (-(yVec A i).1, -(yVec A i).2) := by
  unfold yVec
  rw [show 7 * (i + 13) = 7 * i + 13 * 7 by ring, wVec_add_mul_13]
  simp

private def tSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  -det2 (yVec A i) (yVec A (i + 1))

private def pSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  det2 (yVec A i) (yVec A (i + 3))

private def uSeq (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) : ℝ :=
  det2 (yVec A i) (yVec A (i + 5))

private lemma det2_yVec_add2 (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    det2 (yVec A i) (yVec A (i + 2)) = -1 := by
  unfold yVec
  rw [show 7 * (i + 2) = (7 * i + 1) + 13 by ring, wVec_add_13, det2_neg_right,
    det2_wVec_succ A hnear (7 * i)]

private lemma tSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    tSeq A (i + 13) = tSeq A i := by
  unfold tSeq
  rw [show i + 13 + 1 = (i + 1) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma pSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    pSeq A (i + 13) = pSeq A i := by
  unfold pSeq
  rw [show i + 13 + 3 = (i + 3) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma uSeq_add_13 (A : Matrix (Fin 2) (Fin 13) ℝ) (i : ℕ) :
    uSeq A (i + 13) = uSeq A i := by
  unfold uSeq
  rw [show i + 13 + 5 = (i + 5) + 13 by omega, yVec_add_13, yVec_add_13,
    det2_neg_left, det2_neg_right, neg_neg]

private lemma plucker_p (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A i * tSeq A (i + 1) = tSeq A i * tSeq A (i + 2) - 1 := by
  have h := det2_plucker (yVec A i) (yVec A (i + 1)) (yVec A (i + 2)) (yVec A (i + 3))
  have h02 := det2_yVec_add2 A hnear i
  have h13 := det2_yVec_add2 A hnear (i + 1)
  have ht0 : det2 (yVec A i) (yVec A (i + 1)) = -tSeq A i := by unfold tSeq; ring
  have ht1 : det2 (yVec A (i + 1)) (yVec A (i + 2)) = -tSeq A (i + 1) := by unfold tSeq; ring
  have ht2 : det2 (yVec A (i + 2)) (yVec A (i + 3)) = -tSeq A (i + 2) := by unfold tSeq; ring
  have hp0 : det2 (yVec A i) (yVec A (i + 3)) = pSeq A i := rfl
  rw [show i + 1 + 2 = i + 3 by omega] at h13
  rw [h02, h13, ht0, ht1, ht2, hp0] at h
  linarith

private lemma plucker_u (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A i * pSeq A (i + 2) + uSeq A i * tSeq A (i + 2) = 1 := by
  have h := det2_plucker (yVec A i) (yVec A (i + 2)) (yVec A (i + 3)) (yVec A (i + 5))
  have h02 := det2_yVec_add2 A hnear i
  have h35 := det2_yVec_add2 A hnear (i + 3)
  have ht2 : det2 (yVec A (i + 2)) (yVec A (i + 3)) = -tSeq A (i + 2) := by unfold tSeq; ring
  have hp0 : det2 (yVec A i) (yVec A (i + 3)) = pSeq A i := rfl
  have hp2 : det2 (yVec A (i + 2)) (yVec A (i + 5)) = pSeq A (i + 2) := by
    unfold pSeq; rw [show i + 2 + 3 = i + 5 by omega]
  have hu0 : det2 (yVec A i) (yVec A (i + 5)) = uSeq A i := rfl
  rw [show i + 3 + 2 = i + 5 by omega] at h35
  rw [h02, h35, ht2, hp0, hp2, hu0] at h
  linarith

private lemma plucker_main (A : Matrix (Fin 2) (Fin 13) ℝ) (hnear : nearNormalized A) (i : ℕ) :
    pSeq A (i + 2) * pSeq A (i + 10) = uSeq A (i + 5) + uSeq A i * uSeq A (i + 10) := by
  have h := det2_plucker (yVec A i) (yVec A (i + 2)) (yVec A (i + 5)) (yVec A (i + 10))
  have h02 := det2_yVec_add2 A hnear i
  have hu0 : det2 (yVec A i) (yVec A (i + 5)) = uSeq A i := rfl
  have hu5 : det2 (yVec A (i + 5)) (yVec A (i + 10)) = uSeq A (i + 5) := by
    unfold uSeq; rw [show i + 5 + 5 = i + 10 by omega]
  have hp2 : det2 (yVec A (i + 2)) (yVec A (i + 5)) = pSeq A (i + 2) := by
    unfold pSeq; rw [show i + 2 + 3 = i + 5 by omega]
  have hu10 : det2 (yVec A (i + 2)) (yVec A (i + 10)) = uSeq A (i + 10) := by
    rw [det2_anticomm, ← det2_neg_right, ← yVec_add_13]
    unfold uSeq
    rw [show i + 10 + 5 = i + 2 + 13 by omega]
  have hp10 : det2 (yVec A i) (yVec A (i + 10)) = pSeq A (i + 10) := by
    rw [det2_anticomm, ← det2_neg_right, ← yVec_add_13]
    unfold pSeq
    rw [show i + 10 + 3 = i + 13 by omega]
  rw [h02, hu0, hu5, hp2, hu10, hp10] at h
  linarith

private lemma tSeq_reg13 (i : ℕ) : tSeq reg13 i = T13 := by
  unfold tSeq yVec
  obtain ⟨p, hp, hdet⟩ := det2_wVec_add7 reg13 (7 * i)
  rw [show 7 * (i + 1) = 7 * i + 7 by omega, hdet, reg13_far p hp, neg_neg]

private noncomputable def p0 : ℝ := (T13 ^ 2 - 1) / T13
private noncomputable def u0 : ℝ := (1 - p0 ^ 2) / T13

private lemma T13_pos : 0 < T13 := by linarith [T13_gt_one]

private lemma p0_eq_reg (i : ℕ) : pSeq reg13 i = p0 := by
  have hp := plucker_p reg13 reg13_near i
  rw [tSeq_reg13, tSeq_reg13, tSeq_reg13] at hp
  unfold p0
  rw [eq_div_iff T13_pos.ne']
  linarith

private lemma u0_eq_reg (i : ℕ) : uSeq reg13 i = u0 := by
  have hu := plucker_u reg13 reg13_near i
  rw [p0_eq_reg, p0_eq_reg, tSeq_reg13] at hu
  unfold u0
  rw [eq_div_iff T13_pos.ne']
  linarith

private lemma reg13_identity : p0 ^ 2 = u0 + u0 ^ 2 := by
  have hm := plucker_main reg13 reg13_near 0
  rw [p0_eq_reg, p0_eq_reg, u0_eq_reg, u0_eq_reg, u0_eq_reg] at hm
  linarith

private lemma T13_poly :
    T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 = 0 := by
  have hT : T13 ≠ 0 := T13_pos.ne'
  have h1 : p0 * T13 = T13 ^ 2 - 1 := div_mul_cancel₀ _ hT
  have h2 : u0 * T13 = 1 - p0 ^ 2 := div_mul_cancel₀ _ hT
  have h3 := reg13_identity
  have hdeg7 :
      (T13 + 1) * (T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1) =
        0 := by
    have h4 : u0 * T13 ^ 3 = -T13 ^ 4 + 3 * T13 ^ 2 - 1 := by
      have : p0 ^ 2 * T13 ^ 2 = (T13 ^ 2 - 1) ^ 2 := by linear_combination (p0 * T13 + T13 ^ 2 - 1) * h1
      linear_combination T13 ^ 2 * h2 - this
    have h5 : (u0 * T13 ^ 3) ^ 2 + T13 ^ 3 * (u0 * T13 ^ 3) - T13 ^ 4 * (p0 * T13) ^ 2 = 0 := by
      linear_combination -T13 ^ 6 * h3
    rw [h4, h1] at h5
    linear_combination -h5
  rcases mul_eq_zero.mp hdeg7 with hpos | hzero
  · linarith [T13_gt_one]
  · exact hzero

private lemma T13_bounds : (141 / 100 : ℝ) < T13 ∧ T13 < 142 / 100 := by
  have hpoly := T13_poly
  have hgt1 := T13_gt_one
  constructor
  · by_contra! hle
    by_cases hmid : T13 ≤ 5 / 4
    · set y : ℝ := T13 - 1
      have hy0 : 0 < y := by linarith
      have hy1 : y ≤ 1 / 4 := by linarith
      have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      have hy3 : y ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := by nlinarith
      have hy4 : y ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith
      have hy5 : y ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := by nlinarith
      have hy6 : y ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := by nlinarith
      have hexp :
          T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
            -1 - 4 * y + 2 * y ^ 2 + 22 * y ^ 3 + 24 * y ^ 4 + 9 * y ^ 5 + y ^ 6 := by
        dsimp only [y]; ring
      linarith
    · let t : ℝ := 141 / 100 - T13
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 16 / 100 := by dsimp only [t]; linarith
      have hexp :
          T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
            ((141 / 100 : ℝ) ^ 6 + 3 * (141 / 100) ^ 5 - 6 * (141 / 100) ^ 4 -
              4 * (141 / 100) ^ 3 + 5 * (141 / 100) ^ 2 + 141 / 100 - 1) -
            t * ((6 * (141 / 100 : ℝ) ^ 5 + 15 * (141 / 100) ^ 4 - 24 * (141 / 100) ^ 3 -
                12 * (141 / 100) ^ 2 + 10 * (141 / 100) + 1) -
              (15 * (141 / 100 : ℝ) ^ 4 + 30 * (141 / 100) ^ 3 - 36 * (141 / 100) ^ 2 -
                12 * (141 / 100) + 5) * t) -
            t ^ 3 * ((20 * (141 / 100 : ℝ) ^ 3 + 30 * (141 / 100) ^ 2 - 24 * (141 / 100) - 4) -
              (15 * (141 / 100 : ℝ) ^ 2 + 15 * (141 / 100) - 6) * t) -
            t ^ 5 * ((6 * (141 / 100 : ℝ) + 3) - t) := by
        dsimp only [t]; ring
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
      have ha1 : 0 ≤ t * ((6 * (141 / 100 : ℝ) ^ 5 + 15 * (141 / 100) ^ 4 -
          24 * (141 / 100) ^ 3 - 12 * (141 / 100) ^ 2 + 10 * (141 / 100) + 1) -
          (15 * (141 / 100 : ℝ) ^ 4 + 30 * (141 / 100) ^ 3 - 36 * (141 / 100) ^ 2 -
            12 * (141 / 100) + 5) * t) := by
        apply mul_nonneg ht0; linarith only [ht1]
      have ha3 : 0 ≤ t ^ 3 * ((20 * (141 / 100 : ℝ) ^ 3 + 30 * (141 / 100) ^ 2 -
          24 * (141 / 100) - 4) -
          (15 * (141 / 100 : ℝ) ^ 2 + 15 * (141 / 100) - 6) * t) := by
        apply mul_nonneg ht3; linarith only [ht1]
      have ha5 : 0 ≤ t ^ 5 * ((6 * (141 / 100 : ℝ) + 3) - t) := by
        apply mul_nonneg ht5; linarith only [ht1]
      have hc0 :
          (141 / 100 : ℝ) ^ 6 + 3 * (141 / 100) ^ 5 - 6 * (141 / 100) ^ 4 -
            4 * (141 / 100) ^ 3 + 5 * (141 / 100) ^ 2 + 141 / 100 - 1 < 0 := by
        norm_num
      linarith only [hpoly, hexp, ha1, ha3, ha5, hc0]
  · by_contra! hge
    let z : ℝ := T13 - 142 / 100
    have hz0 : 0 ≤ z := by dsimp only [z]; linarith only [hge]
    have hexp :
        T13 ^ 6 + 3 * T13 ^ 5 - 6 * T13 ^ 4 - 4 * T13 ^ 3 + 5 * T13 ^ 2 + T13 - 1 =
          ((142 / 100 : ℝ) ^ 6 + 3 * (142 / 100) ^ 5 - 6 * (142 / 100) ^ 4 -
            4 * (142 / 100) ^ 3 + 5 * (142 / 100) ^ 2 + 142 / 100 - 1) +
          (6 * (142 / 100 : ℝ) ^ 5 + 15 * (142 / 100) ^ 4 - 24 * (142 / 100) ^ 3 -
            12 * (142 / 100) ^ 2 + 10 * (142 / 100) + 1) * z +
          (15 * (142 / 100 : ℝ) ^ 4 + 30 * (142 / 100) ^ 3 - 36 * (142 / 100) ^ 2 -
            12 * (142 / 100) + 5) * z ^ 2 +
          (20 * (142 / 100 : ℝ) ^ 3 + 30 * (142 / 100) ^ 2 - 24 * (142 / 100) - 4) * z ^ 3 +
          (15 * (142 / 100 : ℝ) ^ 2 + 15 * (142 / 100) - 6) * z ^ 4 +
          (6 * (142 / 100 : ℝ) + 3) * z ^ 5 + z ^ 6 := by
      dsimp only [z]; ring
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
    have hz4 : 0 ≤ z ^ 4 := pow_nonneg hz0 4
    have hz5 : 0 ≤ z ^ 5 := pow_nonneg hz0 5
    have hz6 : 0 ≤ z ^ 6 := pow_nonneg hz0 6
    linarith only [hpoly, hexp, hz0, hz2, hz3, hz4, hz5, hz6]

private lemma p0_pos : 0 < p0 := by
  unfold p0
  have h1 := T13_gt_one
  exact div_pos (by nlinarith) T13_pos

private noncomputable def c1 : ℝ := 1 / T13
private noncomputable def c2 : ℝ := 1 - 1 / T13 ^ 2
private noncomputable def K13 : ℝ := p0 * (p0 + c2 * (u0 + 1 / 2))

private lemma c1_c2_identities :
    p0 = c2 * T13 ∧ u0 = c1 - c2 * p0 ∧ 0 < c1 ∧ 0 < c2 ∧ c2 < 1 ∧ 0 < K13 := by
  have hT := T13_pos
  have hgt := T13_gt_one
  have hp0 := p0_pos
  have hp : p0 = c2 * T13 := by unfold p0 c2; field_simp [hT.ne']
  have hu : u0 = c1 - c2 * p0 := by
    unfold u0 c1 c2 p0
    field_simp [hT.ne']
  have hc1 : 0 < c1 := by unfold c1; positivity
  have hc2_pos : 0 < c2 := by
    unfold c2
    have h1 : 1 < T13 ^ 2 := by nlinarith
    have h2 : 1 / T13 ^ 2 < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hc2_lt : c2 < 1 := by unfold c2; linarith [show (0 : ℝ) < 1 / T13 ^ 2 by positivity]
  have hu0_pos : 0 < u0 := by
    obtain ⟨hlo, hhi⟩ := T13_bounds
    have hp_lt : p0 < 1 := by
      unfold p0
      rw [div_lt_one hT]
      nlinarith
    unfold u0
    exact div_pos (by nlinarith) hT
  have hK : 0 < K13 := by unfold K13; positivity
  exact ⟨hp, hu, hc1, hc2_pos, hc2_lt, hK⟩

private lemma quad_log_bound {A B s r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) (hr : 0 < r) :
    (2 * A * r ^ 2 + B * r) * Real.log (s / r) ≤ A * (s ^ 2 - r ^ 2) + B * (s - r) := by
  have h1 : Real.log (s / r) ≤ s / r - 1 := Real.log_le_sub_one_of_pos (div_pos hs hr)
  have h2 : Real.log ((s / r) ^ 2) ≤ (s / r) ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos hs hr))
  rw [Real.log_pow] at h2
  push_cast at h2
  have hb1 : B * r * Real.log (s / r) ≤ B * (s - r) := by
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hr.le)
    have heq : B * r * (s / r - 1) = B * (s - r) := by field_simp [hr.ne']
    linarith
  have hb2 : A * r ^ 2 * (2 * Real.log (s / r)) ≤ A * (s ^ 2 - r ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA (sq_nonneg r))
    have heq : A * r ^ 2 * ((s / r) ^ 2 - 1) = A * (s ^ 2 - r ^ 2) := by field_simp [hr.ne']
    linarith
  linarith

private lemma corner_UU {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (c1 - c2 * X) * (c1 - c2 * Y) - ((c1 - c2 * X) + (c1 - c2 * Y)) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, _⟩ := c1_c2_identities
  have hp0 := p0_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  have hamgm : 2 * s ≤ X + Y := by
    have hsq : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt X * Real.sqrt Y = s := (Real.sqrt_mul hX.le Y).symm
    nlinarith [Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
  set A : ℝ := 1 - c2 ^ 2
  set B : ℝ := 2 * c2 * (c1 + 1 / 2)
  have hA : 0 ≤ A := by dsimp only [A]; nlinarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef : 2 * A * p0 ^ 2 + B * p0 = 2 * K13 := by
    dsimp only [A, B]; unfold K13
    rw [hu]; ring
  have hconst : A * p0 ^ 2 + B * p0 - (c1 ^ 2 + c1) = 0 := by
    have hreg := reg13_identity
    rw [hu] at hreg
    dsimp only [A, B]
    linarith
  have hql := quad_log_bound hA hB hs hp0
  rw [hcoef] at hql
  have hrhs :
      X * Y - (c1 - c2 * X) * (c1 - c2 * Y) - ((c1 - c2 * X) + (c1 - c2 * Y)) / 2 =
        A * s ^ 2 + c2 * (c1 + 1 / 2) * (X + Y) - (c1 ^ 2 + c1) := by
    dsimp only [A]; rw [hs2]; ring
  have hBstep : B * s ≤ c2 * (c1 + 1 / 2) * (X + Y) := by
    have hpos : 0 ≤ c2 * (c1 + 1 / 2) := by positivity
    dsimp only [B]
    nlinarith
  rw [hlog, hrhs]
  linarith

private lemma corner_LL {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (-X) * (-Y) - (-X + -Y) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, hK⟩ := c1_c2_identities
  obtain ⟨hlo, hhi⟩ := T13_bounds
  have hp0 := p0_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  have hamgm : 2 * s ≤ X + Y := by
    have hsq : 0 ≤ (Real.sqrt X - Real.sqrt Y) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt X * Real.sqrt Y = s := (Real.sqrt_mul hX.le Y).symm
    nlinarith [Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
  have hratio : 2 * K13 / p0 ≤ (133 / 100 : ℝ) ^ 3 := by
    have hT := T13_pos
    have h1 : 2 * K13 / p0 = 2 * (p0 + c2 * (u0 + 1 / 2)) := by
      unfold K13; field_simp [hp0.ne']
    rw [h1]
    have hp_ub : p0 ≤ 716 / 1000 := by
      unfold p0; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
    have hp_lb : 700 / 1000 ≤ p0 := by
      unfold p0; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
    have hc2_ub : c2 ≤ 505 / 1000 := by
      unfold c2
      have hsq2 : T13 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by nlinarith only [hlo, hhi]
      have hinv : 1 / (142 / 100 : ℝ) ^ 2 ≤ 1 / T13 ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq2
      linarith
    have hu_ub : u0 ≤ 362 / 1000 := by
      unfold u0; rw [div_le_iff₀ hT]; nlinarith only [hp_lb, hlo]
    have hu_pos : 0 ≤ u0 + 1 / 2 := by
      have : 0 < u0 := by unfold u0; exact div_pos (by nlinarith only [hp_ub, hp_lb]) hT
      linarith
    nlinarith only [hp_ub, hc2, hc2_ub, hu_ub, hu_pos]
  have hlog_ratio : Real.log (2 * K13 / p0) ≤ 99 / 100 := by
    have hstep1 : Real.log (2 * K13 / p0) ≤ Real.log ((133 / 100 : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) hratio
    have hstep2 : Real.log ((133 / 100 : ℝ) ^ 3) = 3 * Real.log (133 / 100) := by
      rw [Real.log_pow]; push_cast; ring
    have hstep3 : Real.log (133 / 100 : ℝ) ≤ 133 / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_split : Real.log (s / p0) = Real.log (s / (2 * K13)) + Real.log (2 * K13 / p0) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hp0.ne', hK.ne']
  have hlog_s : Real.log (s / (2 * K13)) ≤ s / (2 * K13) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hmul : 2 * K13 * Real.log (s / p0) ≤ s := by
    rw [hlog_split]
    have hle : Real.log (s / (2 * K13)) + Real.log (2 * K13 / p0) ≤ s / (2 * K13) - 1 / 100 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K13)
    have heq : 2 * K13 * (s / (2 * K13) - 1 / 100) = s - (2 / 100) * K13 := by
      field_simp [hK.ne']
    linarith
  have hrhs : X * Y - (-X) * (-Y) - (-X + -Y) / 2 = (X + Y) / 2 := by ring
  rw [hlog, hrhs]
  linarith

private lemma corner_LU {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (-X) * (c1 - c2 * Y) - (-X + (c1 - c2 * Y)) / 2 := by
  obtain ⟨_, hu, hc1, hc2, hc2_lt, hK⟩ := c1_c2_identities
  obtain ⟨hlo, hhi⟩ := T13_bounds
  have hp0 := p0_pos
  have hT := T13_pos
  set s := Real.sqrt (X * Y)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hs2 : s ^ 2 = X * Y := Real.sq_sqrt (mul_pos hX hY).le
  have hlog : Real.log (X * Y / p0 ^ 2) = 2 * Real.log (s / p0) := by
    rw [show X * Y / p0 ^ 2 = (s / p0) ^ 2 by rw [div_pow, hs2], Real.log_pow]
    push_cast; ring
  set A : ℝ := 1 - c2
  let r : ℝ := 9 / 10
  have hr : 0 < r := by norm_num [r]
  set B : ℝ := (2 * K13 - 2 * A * r ^ 2) / r
  have hp_lb : 700 / 1000 ≤ p0 := by unfold p0; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
  have hp_ub : p0 ≤ 716 / 1000 := by unfold p0; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc1_lb : 704 / 1000 ≤ c1 := by
    unfold c1; rw [le_div_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc1_ub : c1 ≤ 710 / 1000 := by
    unfold c1; rw [div_le_iff₀ hT]; nlinarith only [hlo, hhi]
  have hc2_lb : 496 / 1000 ≤ c2 := by
    unfold c2
    have hsq : (141 / 100 : ℝ) ^ 2 ≤ T13 ^ 2 := by nlinarith only [hlo, hhi]
    have hinv : 1 / T13 ^ 2 ≤ 1 / (141 / 100 : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq
    linarith
  have hc2_ub : c2 ≤ 505 / 1000 := by
    unfold c2
    have hsq2 : T13 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by nlinarith only [hlo, hhi]
    have hinv : 1 / (142 / 100 : ℝ) ^ 2 ≤ 1 / T13 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hsq2
    linarith
  have hu_lb : 340 / 1000 ≤ u0 := by unfold u0; rw [le_div_iff₀ hT]; nlinarith only [hp_ub, hp_lb, hhi]
  have hu_ub : u0 ≤ 362 / 1000 := by unfold u0; rw [div_le_iff₀ hT]; nlinarith only [hp_lb, hlo]
  have hK_lb : 780 / 1000 ≤ K13 := by
    unfold K13
    have h1 : 700 / 1000 + (496 / 1000) * (340 / 1000 + 1 / 2) ≤ p0 + c2 * (u0 + 1 / 2) := by
      nlinarith only [hp_lb, hc2_lb, hu_lb]
    nlinarith only [hp_lb, h1]
  have hK_ub : K13 ≤ 826 / 1000 := by
    unfold K13
    have h1 : p0 + c2 * (u0 + 1 / 2) ≤ 716 / 1000 + (505 / 1000) * (362 / 1000 + 1 / 2) := by
      nlinarith only [hp_ub, hc2, hc2_ub, hu_ub, hu_lb]
    nlinarith only [hp_ub, hp_lb, h1]
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B, A, r]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)]
    linarith only [hK_lb, hc2_lb]
  have hB_ub : B ≤ 105 / 100 := by
    dsimp only [B, A, r]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)]
    linarith only [hK_ub, hc2_ub]
  have hamgm : B * s ≤ (c1 + 1 / 2) * X + (c2 / 2) * Y := by
    have h4 : B ^ 2 ≤ 4 * (c1 + 1 / 2) * (c2 / 2) := by
      nlinarith only [hB_nonneg, hB_ub, hc1_lb, hc2_lb]
    have hsq : 0 ≤ (Real.sqrt ((c1 + 1 / 2) * X) - Real.sqrt ((c2 / 2) * Y)) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt ((c1 + 1 / 2) * X) ^ 2 = (c1 + 1 / 2) * X :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((c2 / 2) * Y) ^ 2 = (c2 / 2) * Y :=
      Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt ((c1 + 1 / 2) * X) * Real.sqrt ((c2 / 2) * Y) =
        Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) * s := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hB_le : B ≤ 2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) := by
      have hsq_rhs : (2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2))) ^ 2 =
          4 * (c1 + 1 / 2) * (c2 / 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith only [h4, hsq_rhs, hB_nonneg, Real.sqrt_nonneg ((c1 + 1 / 2) * (c2 / 2))]
    have hmul_s : B * s ≤ 2 * Real.sqrt ((c1 + 1 / 2) * (c2 / 2)) * s :=
      mul_le_mul_of_nonneg_right hB_le hs.le
    nlinarith only [hsq, h1, h2, hprod, hmul_s]
  have hcoef : 2 * A * r ^ 2 + B * r = 2 * K13 := by
    dsimp only [B]; field_simp [hr.ne']; ring
  have hql := quad_log_bound (by dsimp only [A]; linarith : 0 ≤ A) hB_nonneg hs hr
  rw [hcoef] at hql
  have hlog_split : Real.log (s / p0) = Real.log (s / r) + Real.log (r / p0) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hp0.ne', hr.ne']
  have hlog_rp : Real.log (r / p0) ≤ r / p0 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hrp_ub : r / p0 ≤ 9 / 7 := by
    dsimp only [r]; rw [div_le_iff₀ hp0]; linarith only [hp_lb]
  have h2Klog : 2 * K13 * Real.log (r / p0) ≤ 2 * K13 * (2 / 7) := by
    apply mul_le_mul_of_nonneg_left (by linarith only [hlog_rp, hrp_ub]) (by positivity)
  have hconst : 2 * K13 * (2 / 7) ≤ A * r ^ 2 + B * r - c1 / 2 := by
    have hBr : B * r = 2 * K13 - 2 * A * r ^ 2 := by linarith only [hcoef]
    rw [hBr]
    dsimp only [A, r]
    linarith only [hK_lb, hc2_lb, hc1_ub]
  have hrhs :
      X * Y - (-X) * (c1 - c2 * Y) - (-X + (c1 - c2 * Y)) / 2 =
        A * s ^ 2 + ((c1 + 1 / 2) * X + (c2 / 2) * Y) - c1 / 2 := by
    dsimp only [A]; rw [hs2]; ring
  rw [hlog, hlog_split, hrhs]
  linarith only [hql, h2Klog, hconst, hamgm]

private lemma affine_seg_min {a b x xL xU M : ℝ} (hL : xL ≤ x) (hU : x ≤ xU)
    (ha : M ≤ a * xL + b) (hb : M ≤ a * xU + b) : M ≤ a * x + b := by
  by_cases ha0 : 0 ≤ a
  · nlinarith only [ha0, hL, ha]
  · nlinarith only [ha0, hU, hb]

private lemma bilinear_rect_min {u uL uU v vL vU M : ℝ}
    (huL : uL ≤ u) (huU : u ≤ uU) (hvL : vL ≤ v) (hvU : v ≤ vU)
    (hLL : M ≤ -(uL * vL) - (uL + vL) / 2)
    (hLU : M ≤ -(uL * vU) - (uL + vU) / 2)
    (hUL : M ≤ -(uU * vL) - (uU + vL) / 2)
    (hUU : M ≤ -(uU * vU) - (uU + vU) / 2) :
    M ≤ -(u * v) - (u + v) / 2 := by
  have hL : M ≤ -(uL * v) - (uL + v) / 2 := by
    have h := affine_seg_min (a := -uL - 1 / 2) (b := -uL / 2) (M := M) hvL hvU
      (by linarith only [hLL]) (by linarith only [hLU])
    linarith only [h]
  have hU : M ≤ -(uU * v) - (uU + v) / 2 := by
    have h := affine_seg_min (a := -uU - 1 / 2) (b := -uU / 2) (M := M) hvL hvU
      (by linarith only [hUL]) (by linarith only [hUU])
    linarith only [h]
  have h := affine_seg_min (a := -v - 1 / 2) (b := -v / 2) (M := M) huL huU
    (by linarith only [hL]) (by linarith only [hU])
  linarith only [h]

private lemma term_bound {X Y t0 t1 t2 t12 : ℝ}
    (hX : 0 < X) (hY : 0 < Y)
    (ht0 : T13 ≤ t0) (ht1 : T13 ≤ t1) (ht2 : T13 ≤ t2) (ht12 : T13 ≤ t12) :
    let u := 1 / t2 - (1 - 1 / (t0 * t2)) * X
    let v := 1 / t12 - (1 - 1 / (t12 * t1)) * Y
    K13 * Real.log (X * Y / p0 ^ 2) ≤ X * Y - u * v - (u + v) / 2 := by
  intro u v
  have hT := T13_pos
  have ht0_pos : 0 < t0 := lt_of_lt_of_le hT ht0
  have ht1_pos : 0 < t1 := lt_of_lt_of_le hT ht1
  have ht2_pos : 0 < t2 := lt_of_lt_of_le hT ht2
  have ht12_pos : 0 < t12 := lt_of_lt_of_le hT ht12
  have huL : -X ≤ u := by
    have h1 : 0 < 1 / t2 := by positivity
    have h2 : 0 < 1 / (t0 * t2) * X := by positivity
    have heq : u = -X + 1 / t2 + 1 / (t0 * t2) * X := by dsimp only [u]; ring
    linarith
  have huU : u ≤ c1 - c2 * X := by
    have h1 : 1 / t2 ≤ 1 / T13 := one_div_le_one_div_of_le hT ht2
    have h2 : 1 / (t0 * t2) ≤ 1 / T13 ^ 2 := by
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hT hT) (mul_le_mul ht0 ht2 hT.le ht0_pos.le)
    have h2x : 1 / (t0 * t2) * X ≤ 1 / T13 ^ 2 * X := mul_le_mul_of_nonneg_right h2 hX.le
    have heq1 : u = -X + 1 / t2 + 1 / (t0 * t2) * X := by dsimp only [u]; ring
    have heq2 : c1 - c2 * X = -X + 1 / T13 + 1 / T13 ^ 2 * X := by unfold c1 c2; ring
    linarith
  have hvL : -Y ≤ v := by
    have h1 : 0 < 1 / t12 := by positivity
    have h2 : 0 < 1 / (t12 * t1) * Y := by positivity
    have heq : v = -Y + 1 / t12 + 1 / (t12 * t1) * Y := by dsimp only [v]; ring
    linarith
  have hvU : v ≤ c1 - c2 * Y := by
    have h1 : 1 / t12 ≤ 1 / T13 := one_div_le_one_div_of_le hT ht12
    have h2 : 1 / (t12 * t1) ≤ 1 / T13 ^ 2 := by
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hT hT) (mul_le_mul ht12 ht1 hT.le ht12_pos.le)
    have h2y : 1 / (t12 * t1) * Y ≤ 1 / T13 ^ 2 * Y := mul_le_mul_of_nonneg_right h2 hY.le
    have heq1 : v = -Y + 1 / t12 + 1 / (t12 * t1) * Y := by dsimp only [v]; ring
    have heq2 : c1 - c2 * Y = -Y + 1 / T13 + 1 / T13 ^ 2 * Y := by unfold c1 c2; ring
    linarith
  have hLL := corner_LL hX hY
  have hLU := corner_LU hX hY
  have hUL : K13 * Real.log (X * Y / p0 ^ 2) ≤
      X * Y - (c1 - c2 * X) * (-Y) - ((c1 - c2 * X) + -Y) / 2 := by
    have h := corner_LU hY hX
    rw [mul_comm Y X] at h
    linarith
  have hUU := corner_UU hX hY
  have hrect := bilinear_rect_min huL huU hvL hvU
    (M := K13 * Real.log (X * Y / p0 ^ 2) - X * Y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

private lemma fin13_sum_shift (f : ℕ → ℝ) (hper : ∀ k, f (k + 13) = f k) (s : ℕ) :
    ∑ i ∈ range 13, f (i + s) = ∑ i ∈ range 13, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 : ∑ i ∈ range 13, f (i + (s + 1)) = ∑ i ∈ range 13, f ((i + 1) + s) := by
      apply sum_congr rfl; intro i _; rw [show i + (s + 1) = i + 1 + s by omega]
    rw [h1]
    have hstep : ∀ g : ℕ → ℝ, (∀ k, g (k + 13) = g k) →
        ∑ i ∈ range 13, g (i + 1) = ∑ i ∈ range 13, g i := by
      intro g hg
      have hsucc := sum_range_succ g 13
      have hsucc' := sum_range_succ' g 13
      rw [hg 0] at hsucc
      linarith
    exact hstep (fun k => f (k + s)) (fun k => by rw [show k + 13 + s = (k + s) + 13 by omega, hper])

private lemma fin13_prod_shift (f : ℕ → ℝ) (hper : ∀ k, f (k + 13) = f k)
    (hne : ∀ k, f k ≠ 0) (s : ℕ) :
    ∏ i ∈ range 13, f (i + s) = ∏ i ∈ range 13, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 : ∏ i ∈ range 13, f (i + (s + 1)) = ∏ i ∈ range 13, f ((i + 1) + s) := by
      apply prod_congr rfl; intro i _; rw [show i + (s + 1) = i + 1 + s by omega]
    rw [h1]
    have hstep : ∀ g : ℕ → ℝ, (∀ k, g (k + 13) = g k) → g 0 ≠ 0 →
        ∏ i ∈ range 13, g (i + 1) = ∏ i ∈ range 13, g i := by
      intro g hg hg0
      have hsucc := prod_range_succ g 13
      have hsucc' := prod_range_succ' g 13
      rw [hg 0] at hsucc
      exact mul_right_cancel₀ hg0 (hsucc'.symm.trans hsucc)
    exact hstep (fun k => f (k + s))
      (fun k => by rw [show k + 13 + s = (k + s) + 13 by omega, hper]) (hne (0 + s))

private theorem main_proof : OMA.R_mo_311964_R1.H2 := by
  intro A ⟨hnear, e, he, hleast⟩
  have hbest : e ≤ -T13 := hleast reg13 reg13_near (-T13) reg13_greatest
  have hcap : ∀ p ∈ chordPairs 13 6, pluckerCoordinate A p ≤ -T13 :=
    fun p hp => (he.2 ⟨p, hp, rfl⟩).trans hbest
  have ht_ge : ∀ i : ℕ, T13 ≤ tSeq A i := by
    intro i
    unfold tSeq yVec
    obtain ⟨p, hp, hdet⟩ := det2_wVec_add7 A (7 * i)
    rw [show 7 * (i + 1) = 7 * i + 7 by omega, hdet]
    linarith [hcap p hp]
  have hT := T13_pos
  have hT1 := T13_gt_one
  have hp0 := p0_pos
  have ht_pos : ∀ i : ℕ, 0 < tSeq A i := fun i => lt_of_lt_of_le hT (ht_ge i)
  have hp_pos : ∀ i : ℕ, 0 < pSeq A i := by
    intro i
    have hp := plucker_p A hnear i
    have hmul : 1 < tSeq A i * tSeq A (i + 2) := by
      have hi := ht_ge i
      have hi2 := ht_ge (i + 2)
      nlinarith
    have hpt : 0 < pSeq A i * tSeq A (i + 1) := by linarith
    exact pos_of_mul_pos_left hpt (ht_pos (i + 1)).le
  have hterm : ∀ i : ℕ,
      K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) ≤
        pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2 := by
    intro i
    set X := tSeq A i / tSeq A (i + 1) * pSeq A (i + 2)
    set Y := tSeq A (i + 1) / tSeq A i * pSeq A (i + 10)
    have hX : 0 < X := mul_pos (div_pos (ht_pos i) (ht_pos (i + 1))) (hp_pos (i + 2))
    have hY : 0 < Y := mul_pos (div_pos (ht_pos (i + 1)) (ht_pos i)) (hp_pos (i + 10))
    have hXY : X * Y = pSeq A (i + 2) * pSeq A (i + 10) := by
      dsimp only [X, Y]
      field_simp [(ht_pos i).ne', (ht_pos (i + 1)).ne']
    have hu_eq : uSeq A i = 1 / tSeq A (i + 2) - (1 - 1 / (tSeq A i * tSeq A (i + 2))) * X := by
      have hpu := plucker_u A hnear i
      have hpp := plucker_p A hnear i
      dsimp only [X]
      have ht0ne := (ht_pos i).ne'
      have ht1ne := (ht_pos (i + 1)).ne'
      have ht2ne := (ht_pos (i + 2)).ne'
      have h1 : uSeq A i = (1 - pSeq A i * pSeq A (i + 2)) / tSeq A (i + 2) := by
        rw [eq_div_iff ht2ne]; linarith
      have h2 : pSeq A i = (tSeq A i * tSeq A (i + 2) - 1) / tSeq A (i + 1) := by
        rw [eq_div_iff ht1ne]; linarith
      rw [h1, h2]
      field_simp [ht0ne, ht1ne, ht2ne]
    have hv_eq : uSeq A (i + 10) =
        1 / tSeq A (i + 12) - (1 - 1 / (tSeq A (i + 12) * tSeq A (i + 1))) * Y := by
      have hpu := plucker_u A hnear (i + 10)
      have hpp := plucker_p A hnear (i + 12)
      rw [show i + 10 + 2 = i + 12 by omega] at hpu
      rw [show i + 12 + 1 = i + 13 by omega, show i + 12 + 2 = (i + 1) + 13 by omega,
        tSeq_add_13, tSeq_add_13] at hpp
      dsimp only [Y]
      have ht0ne := (ht_pos i).ne'
      have ht1ne := (ht_pos (i + 1)).ne'
      have ht12ne := (ht_pos (i + 12)).ne'
      have h1 : uSeq A (i + 10) =
          (1 - pSeq A (i + 10) * pSeq A (i + 12)) / tSeq A (i + 12) := by
        rw [eq_div_iff ht12ne]; linarith
      have h2 : pSeq A (i + 12) = (tSeq A (i + 12) * tSeq A (i + 1) - 1) / tSeq A i := by
        rw [eq_div_iff ht0ne]; linarith
      rw [h1, h2]
      field_simp [ht0ne, ht1ne, ht12ne]
    have hb := term_bound hX hY (ht_ge i) (ht_ge (i + 1)) (ht_ge (i + 2)) (ht_ge (i + 12))
    rw [hXY, ← hu_eq, ← hv_eq] at hb
    exact hb
  have hsum_le :
      ∑ i ∈ range 13, K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) ≤
        ∑ i ∈ range 13,
          (pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
            (uSeq A i + uSeq A (i + 10)) / 2) :=
    sum_le_sum (fun i _ => hterm i)
  have hrhs_zero :
      ∑ i ∈ range 13,
        (pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2) = 0 := by
    have hmain : ∀ i ∈ range 13,
        pSeq A (i + 2) * pSeq A (i + 10) - uSeq A i * uSeq A (i + 10) -
          (uSeq A i + uSeq A (i + 10)) / 2 =
          uSeq A (i + 5) - (uSeq A i + uSeq A (i + 10)) / 2 := by
      intro i _
      linarith [plucker_main A hnear i]
    rw [sum_congr rfl hmain, sum_sub_distrib]
    have hdiv : ∑ i ∈ range 13, (uSeq A i + uSeq A (i + 10)) / 2 =
        ((∑ i ∈ range 13, uSeq A i) + ∑ i ∈ range 13, uSeq A (i + 10)) / 2 := by
      rw [← sum_add_distrib, ← sum_div]
    rw [hdiv, fin13_sum_shift (uSeq A) (uSeq_add_13 A) 5,
      fin13_sum_shift (uSeq A) (uSeq_add_13 A) 10]
    ring
  have hlhs_eq :
      ∑ i ∈ range 13, K13 * Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) =
        2 * K13 * ∑ i ∈ range 13, Real.log (pSeq A i / p0) := by
    rw [← mul_sum]
    have hsplit : ∀ i ∈ range 13,
        Real.log (pSeq A (i + 2) * pSeq A (i + 10) / p0 ^ 2) =
          Real.log (pSeq A (i + 2) / p0) + Real.log (pSeq A (i + 10) / p0) := by
      intro i _
      rw [← Real.log_mul (div_pos (hp_pos (i + 2)) hp0).ne' (div_pos (hp_pos (i + 10)) hp0).ne']
      congr 1; ring
    rw [sum_congr rfl hsplit, sum_add_distrib,
      fin13_sum_shift (fun k => Real.log (pSeq A k / p0)) (fun k => by rw [pSeq_add_13]) 2,
      fin13_sum_shift (fun k => Real.log (pSeq A k / p0)) (fun k => by rw [pSeq_add_13]) 10]
    ring
  have hlog_le_zero : ∑ i ∈ range 13, Real.log (pSeq A i / p0) ≤ 0 := by
    have hK := c1_c2_identities.2.2.2.2.2
    rw [hlhs_eq, hrhs_zero] at hsum_le
    nlinarith
  have hprod_le : ∏ i ∈ range 13, (pSeq A i / p0) ≤ 1 := by
    have hlog_prod : Real.log (∏ i ∈ range 13, (pSeq A i / p0)) =
        ∑ i ∈ range 13, Real.log (pSeq A i / p0) :=
      Real.log_prod (fun i _ => (div_pos (hp_pos i) hp0).ne')
    rw [← hlog_prod] at hlog_le_zero
    have hpos_prod : 0 < ∏ i ∈ range 13, (pSeq A i / p0) :=
      prod_pos (fun i _ => div_pos (hp_pos i) hp0)
    have hexp := Real.exp_le_exp.mpr hlog_le_zero
    rwa [Real.exp_log hpos_prod, Real.exp_zero] at hexp
  have hfactor : ∀ i : ℕ,
      pSeq A i * tSeq A (i + 1) = (tSeq A i * tSeq A (i + 2)) * (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    intro i
    have hne1 : tSeq A i ≠ 0 := (ht_pos i).ne'
    have hne2 : tSeq A (i + 2) ≠ 0 := (ht_pos (i + 2)).ne'
    rw [plucker_p A hnear i]
    field_simp [hne1, hne2]
  have hprod_p :
      ∏ i ∈ range 13, pSeq A i =
        (∏ i ∈ range 13, tSeq A i) *
          ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    have hmul :
        (∏ i ∈ range 13, pSeq A i) * ∏ i ∈ range 13, tSeq A (i + 1) =
          (∏ i ∈ range 13, tSeq A i) * (∏ i ∈ range 13, tSeq A (i + 2)) *
            ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact hfactor i
    rw [fin13_prod_shift (tSeq A) (tSeq_add_13 A) (fun k => (ht_pos k).ne') 1,
      fin13_prod_shift (tSeq A) (tSeq_add_13 A) (fun k => (ht_pos k).ne') 2] at hmul
    have htp : ∏ i ∈ range 13, tSeq A i ≠ 0 := (prod_pos (fun i _ => ht_pos i)).ne'
    have hmul' :
        (∏ i ∈ range 13, pSeq A i) * ∏ i ∈ range 13, tSeq A i =
          ((∏ i ∈ range 13, tSeq A i) * ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2)))) *
            ∏ i ∈ range 13, tSeq A i := by linarith
    exact mul_right_cancel₀ htp hmul'
  have hprod_p0 : ∏ i ∈ range 13, p0 = T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by
    rw [prod_const, card_range, ← mul_pow]
    congr 1
    unfold p0
    field_simp [hT.ne']
  have hprod_p_le : ∏ i ∈ range 13, pSeq A i ≤ T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by
    rw [← hprod_p0]
    rw [prod_div_distrib, div_le_one (prod_pos (fun _ _ => hp0))] at hprod_le
    exact hprod_le
  have hprod_t_ge : T13 ^ 13 ≤ ∏ i ∈ range 13, tSeq A i := by
    calc T13 ^ 13 = ∏ _i ∈ range 13, T13 := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range 13, tSeq A i := prod_le_prod (fun _ _ => hT.le) (fun i _ => ht_ge i)
  have hprod_fac_ge : (1 - 1 / T13 ^ 2) ^ 13 ≤
      ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
    have hbase : 0 < 1 - 1 / T13 ^ 2 := c1_c2_identities.2.2.2.1
    calc (1 - 1 / T13 ^ 2) ^ 13 = ∏ _i ∈ range 13, (1 - 1 / T13 ^ 2) := by
          rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) := by
          apply prod_le_prod (fun _ _ => hbase.le)
          intro i _
          have hmul_ge : T13 ^ 2 ≤ tSeq A i * tSeq A (i + 2) := by
            rw [sq]; exact mul_le_mul (ht_ge i) (ht_ge (i + 2)) hT.le (ht_pos i).le
          have hinv : 1 / (tSeq A i * tSeq A (i + 2)) ≤ 1 / T13 ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hT) hmul_ge
          linarith
  have hprod_t_eq : ∏ i ∈ range 13, tSeq A i = T13 ^ 13 := by
    have hfac_pos : 0 < (1 - 1 / T13 ^ 2) ^ 13 := pow_pos c1_c2_identities.2.2.2.1 13
    have hmul_ge : T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 ≤
        (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 :=
      mul_le_mul_of_nonneg_right hprod_t_ge hfac_pos.le
    have hmul_ge2 : (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 ≤
        (∏ i ∈ range 13, tSeq A i) * ∏ i ∈ range 13, (1 - 1 / (tSeq A i * tSeq A (i + 2))) :=
      mul_le_mul_of_nonneg_left hprod_fac_ge (prod_pos (fun i _ => ht_pos i)).le
    have heq : (∏ i ∈ range 13, tSeq A i) * (1 - 1 / T13 ^ 2) ^ 13 =
        T13 ^ 13 * (1 - 1 / T13 ^ 2) ^ 13 := by linarith [hprod_p, hprod_p_le]
    exact mul_right_cancel₀ hfac_pos.ne' heq
  have ht_eq : ∀ i ∈ range 13, tSeq A i = T13 := by
    intro i hi
    by_contra hne
    have hlt : T13 < tSeq A i := lt_of_le_of_ne (ht_ge i) (Ne.symm hne)
    have hstrict : T13 ^ 13 < ∏ j ∈ range 13, tSeq A j := by
      have h1 : ∏ j ∈ range 13, T13 = T13 * ∏ j ∈ (range 13).erase i, T13 :=
        (mul_prod_erase (range 13) (fun _ => T13) hi).symm
      have h2 : ∏ j ∈ range 13, tSeq A j = tSeq A i * ∏ j ∈ (range 13).erase i, tSeq A j :=
        (mul_prod_erase (range 13) (tSeq A) hi).symm
      have hrest : ∏ j ∈ (range 13).erase i, T13 ≤ ∏ j ∈ (range 13).erase i, tSeq A j :=
        prod_le_prod (fun _ _ => hT.le) (fun j _ => ht_ge j)
      have hrest_pos : 0 < ∏ j ∈ (range 13).erase i, T13 := prod_pos (fun _ _ => hT)
      have hlt1 : T13 * ∏ j ∈ (range 13).erase i, T13 <
          tSeq A i * ∏ j ∈ (range 13).erase i, T13 :=
        mul_lt_mul_of_pos_right hlt hrest_pos
      have hle2 : tSeq A i * ∏ j ∈ (range 13).erase i, T13 ≤
          tSeq A i * ∏ j ∈ (range 13).erase i, tSeq A j :=
        mul_le_mul_of_nonneg_left hrest (ht_pos i).le
      rw [show T13 ^ 13 = ∏ _j ∈ range 13, T13 by rw [prod_const, card_range], h1, h2]
      linarith
    linarith
  refine ⟨-T13, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := plucker_far_eq_det2_wVec A p hp
  have hti := ht_eq i.val (mem_range.mpr i.isLt)
  unfold tSeq yVec at hti
  rw [show 7 * (i.val + 1) = 7 * i.val + 7 by omega] at hti
  linarith

end OMA.P_mo_311964_R1_H2

theorem r1h2 : OMA.R_mo_311964_R1.H2 := OMA.P_mo_311964_R1_H2.main_proof


-- Credit: @mrcoven94
/-!
For MathOverflow 311964 at dimension 15, the regular pentagon gives a sharp bound
on the far minors. In star order, three cycles of length five force every
far minor of a minimizer to equal $-(1 + \sqrt{5})/2$.
-/

open OMA.S_mo_311964
open Real (goldenRatio goldenRatio_pos goldenRatio_sq)

namespace Fifteen

private noncomputable def D (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

private lemma skew (x y : ℝ × ℝ) : D x y = - D y x := by unfold D; ring

private lemma self_det (x : ℝ × ℝ) : D x x = 0 := by unfold D; ring

private lemma shift {n : ℕ} [NeZero n] (f : Fin n → ℝ) (k : Fin n) :
    ∑ i, f (i + k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

-- Since 8m is even, the sign from reducing 8m modulo 15 is the parity
-- of its residue. Interchanging the two rows reverses orientation.
private def idx (i : Fin 15) := 8 * i

private def chord (i k : Fin 15) :=
  (min (idx i) (idx (i + k)), max (idx i) (idx (i + k)))

private noncomputable def signOf (j : Fin 15) : ℝ :=
  if j.val % 2 = 0 then 1 else -1

private noncomputable def starCols (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :=
  (signOf (idx i) * A 1 (idx i), signOf (idx i) * A 0 (idx i))

private lemma star_det (A : Matrix (Fin 2) (Fin 15) ℝ) (i k : Fin 15) :
    D (starCols A i) (starCols A (i + k)) =
      (if idx i ≤ idx (i + k) then -1 else 1) *
      signOf (idx i) * signOf (idx (i + k)) * pluckerCoordinate A (chord i k) := by
  unfold D starCols chord pluckerCoordinate
  by_cases h : idx i ≤ idx (i + k)
  · simp only [if_pos h, min_eq_left h, max_eq_right h]
    ring
  · simp only [if_neg h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    ring

private lemma star_near (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :
    D (starCols A i) (starCols A (i + 2)) = pluckerCoordinate A (chord i 2) := by
  have h : ∀ m : Fin 15, idx m ≤ idx (m + 2) ↔
      (idx m).val % 2 ≠ (idx (m + 2)).val % 2 := by decide
  simp only [star_det, h]
  unfold signOf
  split_ifs <;> first | ring1 | omega

private lemma star_far (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :
    D (starCols A i) (starCols A (i + 1)) = -pluckerCoordinate A (chord i 1) := by
  have h : ∀ m : Fin 15, idx m ≤ idx (m + 1) ↔
      (idx m).val % 2 = (idx (m + 1)).val % 2 := by decide
  simp only [star_det, h]
  unfold signOf
  split_ifs <;> first | ring1 | omega

private lemma near_mem : ∀ i, chord i 2 ∈ chordPairs 15 1 := by decide
private lemma far_mem : ∀ i, chord i 1 ∈ chordPairs 15 7 := by decide

set_option maxRecDepth 5000 in
private lemma near_cover : ∀ p ∈ chordPairs 15 1, ∃ i, chord i 2 = p := by decide

set_option maxRecDepth 5000 in
private lemma far_cover : ∀ p ∈ chordPairs 15 7, ∃ i, chord i 1 = p := by decide

private noncomputable def pentagon : Fin 5 → ℝ × ℝ :=
  ![(1, 0), (0, goldenRatio), (-1, 1), (1 - goldenRatio, -1),
    (goldenRatio - 1, -goldenRatio)]

private lemma pentagon_det (j : Fin 5) :
    D (pentagon j) (pentagon (j + 1)) = goldenRatio ∧
    D (pentagon j) (pentagon (j + 2)) = 1 := by
  fin_cases j
  · change 1 * goldenRatio - 0 * 0 = goldenRatio ∧ (1 : ℝ) * 1 - 0 * (-1) = 1
    simp
  · change 0 * 1 - goldenRatio * (-1) = goldenRatio ∧
      0 * (-1) - goldenRatio * (1 - goldenRatio) = 1
    constructor <;> linarith only [goldenRatio_sq]
  · change (-1) * (-1) - 1 * (1 - goldenRatio) = goldenRatio ∧
      (-1) * (-goldenRatio) - 1 * (goldenRatio - 1) = 1
    constructor <;> ring
  · change (1 - goldenRatio) * (-goldenRatio) - (-1) * (goldenRatio - 1) = goldenRatio ∧
      (1 - goldenRatio) * 0 - (-1) * 1 = 1
    constructor <;> linarith only [goldenRatio_sq]
  · change (goldenRatio - 1) * 0 - (-goldenRatio) * 1 = goldenRatio ∧
      (goldenRatio - 1) * goldenRatio - (-goldenRatio) * 0 = 1
    constructor <;> linarith only [goldenRatio_sq]

private def residue (i : Fin 15) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def reg15 : Matrix (Fin 2) (Fin 15) ℝ :=
  fun r j => signOf j * (if r = 0 then (pentagon (residue (2 * j))).2
    else (pentagon (residue (2 * j))).1)

private lemma star_reg (i : Fin 15) : starCols reg15 i = pentagon (residue i) := by
  have h : ∀ m : Fin 15, 2 * idx m = m := by decide
  simp only [starCols, reg15, h, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  unfold signOf
  split <;> simp

private lemma reg_near : nearNormalized reg15 := by
  intro p hp
  obtain ⟨i, rfl⟩ := near_cover p hp
  have h : ∀ m : Fin 15, residue (m + 2) = residue m + 2 := by decide
  rw [← star_near, star_reg, star_reg, h]
  exact (pentagon_det _).2

private lemma reg_far (p) (hp : p ∈ chordPairs 15 7) :
    pluckerCoordinate reg15 p = -goldenRatio := by
  obtain ⟨i, rfl⟩ := far_cover p hp
  have h : ∀ m : Fin 15, residue (m + 1) = residue m + 1 := by decide
  have e := star_far reg15 i
  rw [star_reg, star_reg, h, (pentagon_det _).1] at e
  exact neg_eq_iff_eq_neg.mp e.symm

private lemma reg_max : IsGreatest (farValues 7 reg15) (-goldenRatio) := by
  refine ⟨⟨chord 0 1, far_mem 0, reg_far _ (far_mem 0)⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (reg_far p hp).le

-- Projecting the three-vector identity against an arbitrary v gives
-- the recurrence simultaneously for both coordinates and all minors.
private lemma three (v a b c : ℝ × ℝ) :
    D b c * D v a + D a b * D v c = D a c * D v b := by
  unfold D
  ring

private noncomputable def weight (t : Fin 15 → ℝ) (i : Fin 15) :=
  t (i + 1) / (t i * t (i + 2) - 1)

private noncomputable def diag (t : Fin 15 → ℝ) (i : Fin 15) :=
  1 / (t (i - 1) * t i) + weight t (i - 3) / t (i - 1) + weight t i / t i

private lemma gap {a b : ℝ} (ha : goldenRatio ≤ a) (hb : goldenRatio ≤ b) :
    0 < a * b - 1 := by
  have h := mul_le_mul ha hb goldenRatio_pos.le (goldenRatio_pos.trans_le ha).le
  linarith only [h, goldenRatio_sq, goldenRatio_pos]

section
variable {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
include ht

private lemma t_pos (i : Fin 15) : 0 < t i := goldenRatio_pos.trans_le (ht i)

private lemma w_pos (i : Fin 15) : 0 < weight t i :=
  div_pos (t_pos ht _) (gap (ht _) (ht _))

private lemma diag_pos (i : Fin 15) : 0 < diag t i :=
  add_pos (add_pos (one_div_pos.mpr (mul_pos (t_pos ht _) (t_pos ht _)))
    (div_pos (w_pos ht _) (t_pos ht _))) (div_pos (w_pos ht _) (t_pos ht _))

variable {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
  (h₂ : ∀ i, D (y i) (y (i + 2)) = 1)
include h₁ h₂

private lemma step_det (i : Fin 15) :
    weight t i * D (y i) (y (i + 3)) = -1 := by
  have e := three (y i) (y (i + 1)) (y (i + 2)) (y (i + 3))
  have a := h₁ (i + 1)
  have b := h₁ (i + 2)
  have c := h₂ (i + 1)
  simp only [add_assoc, Fin.reduceAdd] at a b c
  rw [a, b, c, h₁, h₂] at e
  unfold weight
  rw [div_mul_eq_mul_div, div_eq_iff (gap (ht i) (ht (i + 2))).ne']
  linarith only [e]

private lemma bridges (v : ℝ × ℝ) (i : Fin 15) :
    weight t i * (D v (y i) + t i * D v (y (i + 3))) + D v (y (i + 1)) = 0 ∧
    weight t i * (t (i + 2) * D v (y i) + D v (y (i + 3))) + D v (y (i + 2)) = 0 := by
  have e := step_det ht h₁ h₂ i
  have first := three v (y i) (y (i + 1)) (y (i + 3))
  have second := three v (y i) (y (i + 2)) (y (i + 3))
  have a := h₂ (i + 1)
  have b := h₁ (i + 2)
  rw [show i + 1 + 2 = i + 3 by omega] at a
  rw [show i + 2 + 1 = i + 3 by omega] at b
  rw [a, h₁] at first
  rw [b, h₂] at second
  constructor
  · linear_combination weight t i * first + D v (y (i + 1)) * e
  · linear_combination weight t i * second + D v (y (i + 2)) * e

private lemma recurrence (v : ℝ × ℝ) (i : Fin 15) :
    weight t (i - 3) * D v (y (i - 3)) + diag t i * D v (y i) +
      weight t i * D v (y (i + 3)) = 0 := by
  have left := (bridges ht h₁ h₂ v (i - 3)).2
  rw [show i - 3 + 2 = i - 1 by omega, sub_add_cancel] at left
  have right := (bridges ht h₁ h₂ v i).1
  have mid := three v (y (i - 1)) (y i) (y (i + 1))
  have a := h₁ (i - 1)
  have b := h₂ (i - 1)
  rw [sub_add_cancel] at a
  rw [show i - 1 + 2 = i + 1 by omega] at b
  rw [h₁, a, b] at mid
  apply mul_left_cancel₀ (mul_pos (t_pos ht (i - 1)) (t_pos ht i)).ne'
  unfold diag
  have ha := (t_pos ht (i - 1)).ne'
  have hb := (t_pos ht i).ne'
  field_simp
  linear_combination t i * left + t (i - 1) * right - mid

end

-- Symmetric form on a five-cycle.
private noncomputable def H (a b x : Fin 5 → ℝ) (j : Fin 5) :=
  b (j - 1) * x (j - 1) + a j * x j + b j * x (j + 1)

private noncomputable def form (a b x y : Fin 5 → ℝ) :=
  ∑ j, (a j * x j * y j + b j * (x j * y (j + 1) + x (j + 1) * y j))

private lemma form_kernel (a b x y : Fin 5 → ℝ) (hy : ∀ j, H a b y j = 0) :
    form a b x y = 0 := by
  have e : ∑ j, x j * H a b y j = 0 := by simp [hy]
  unfold H at e
  simp only [mul_add, Finset.sum_add_distrib] at e
  rw [← shift (fun j => x j * (b (j - 1) * y (j - 1))) 1] at e
  simp only [add_sub_cancel_right] at e
  rw [← e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold form
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma form_sub (a b x g : Fin 5 → ℝ) (hg : ∀ j, H a b g j = 0) (c : ℝ) :
    form a b x x = form a b (fun j => x j - c * g j) (fun j => x j - c * g j) := by
  calc
    _ = form a b x x - form a b (fun j => 2 * c * x j - c ^ 2 * g j) g := by
      rw [form_kernel _ _ _ _ hg, sub_zero]
    _ = _ := by
      unfold form
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma form_squares (a b f u : Fin 5 → ℝ) (hf : ∀ j, H a b f j = 0) :
    form a b (fun j => f j * u j) (fun j => f j * u j) =
      ∑ j, -b j * f j * f (j + 1) * (u j - u (j + 1)) ^ 2 := by
  rw [← sub_zero (form _ _ _ _), ← form_kernel a b (fun j => f j * u j ^ 2) f hf]
  unfold form
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma form_nonneg (a b : Fin 5 → ℝ) (z : Fin 5 → ℝ × ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hd : ∀ j, b j * D (z j) (z (j + 1)) = -1)
    (hk : ∀ v j, H a b (fun k => D v (z k)) j = 0) (x : Fin 5 → ℝ) :
    0 ≤ form a b x x := by
  have neg (j) : D (z j) (z (j + 1)) < 0 := by
    apply neg_of_mul_neg_right _ (hb j).le
    rw [hd]
    norm_num
  have pos (j) : 0 < D (z j) (z (j + 2)) := by
    have e := hk (z j) (j + 1)
    dsimp only [H] at e
    rw [add_sub_cancel_right, self_det, show j + 1 + 1 = j + 2 by omega] at e
    apply pos_of_mul_pos_right _ (hb (j + 1)).le
    linarith only [e, mul_neg_of_pos_of_neg (ha (j + 1)) (neg j)]
  let f (j) := D (z 0) (z j)
  let g (j) := D (z 1) (z j)
  have g0 : 0 < g 0 := by
    unfold g
    rw [skew]
    exact neg_pos.mpr (neg 0)
  have f1 : f 1 < 0 := neg 0
  have f2 : 0 < f 2 := pos 0
  have f3 : f 3 < 0 := by
    unfold f
    rw [skew]
    exact neg_neg_of_pos (pos 3)
  have f4 : 0 < f 4 := by
    unfold f
    rw [skew]
    exact neg_pos.mpr (neg 4)
  -- Subtract a kernel vector to make v vanish at the only zero of f.
  let v (j) := x j - x 0 / g 0 * g j
  let u (j) := v j / f j
  have factor : v = fun j => f j * u j := by
    funext j
    by_cases h : j = 0
    · subst j
      simp [u, v, g0.ne']
    have ne : f j ≠ 0 := by
      fin_cases j
      · exact (h rfl).elim
      · exact f1.ne
      · exact f2.ne'
      · exact f3.ne
      · exact f4.ne'
    exact (mul_div_cancel₀ _ ne).symm
  have alt (j : Fin 5) : f j * f (j + 1) ≤ 0 := by
    have f0 : f 0 = 0 := self_det _
    fin_cases j
    · change f 0 * f 1 ≤ 0
      rw [f0, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg f1.le f2.le
    · exact mul_nonpos_of_nonneg_of_nonpos f2.le f3.le
    · exact mul_nonpos_of_nonpos_of_nonneg f3.le f4.le
    · change f 4 * f 0 ≤ 0
      rw [f0, mul_zero]
  rw [form_sub a b x g (hk (z 1)) (x 0 / g 0)]
  change 0 ≤ form a b v v
  rw [factor, form_squares a b f u (hk (z 0))]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (sq_nonneg _)
  rw [mul_assoc]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hb j).le) (alt j)

private noncomputable def wave : Fin 5 → ℝ := ![0, 1, -goldenRatio, goldenRatio, -1]

private lemma sum_five (f : Fin 5 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

-- Average each edge over the five shifts before summing over the cycle.
private lemma average_term (a b s t : ℝ) (j : Fin 5) :
    ∑ l, (a * (s * wave (l + j)) * (s * wave (l + j)) +
      b * ((s * wave (l + j)) * (t * wave (l + (j + 1))) +
        (t * wave (l + (j + 1))) * (s * wave (l + j)))) =
    (2 + 2 * goldenRatio ^ 2) * (a * s ^ 2 - goldenRatio * b * s * t) := by
  let term (x y : ℝ) := a * (s * x) * (s * x) + b * ((s * x) * (t * y) + (t * y) * (s * x))
  simp only [← add_assoc]
  rw [shift (fun k => term (wave k) (wave (k + 1))) j, sum_five]
  change term 0 1 + (term 1 (-goldenRatio) +
    (term (-goldenRatio) goldenRatio + (term goldenRatio (-1) + term (-1) 0))) = _
  unfold term
  linear_combination 2 * goldenRatio * b * s * t * goldenRatio_sq

private lemma average (a b s : Fin 5 → ℝ) (h : ∀ x, 0 ≤ form a b x x) :
    0 ≤ ∑ j, (a j * s j ^ 2 - goldenRatio * b j * s j * s (j + 1)) := by
  let x (l j : Fin 5) := s j * wave (l + j)
  have e : 0 ≤ ∑ l, form a b (x l) (x l) :=
    Finset.sum_nonneg fun l _ => h (x l)
  unfold form at e
  rw [Finset.sum_comm] at e
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 + 2 * goldenRatio ^ 2 by positivity)
  rw [Finset.mul_sum]
  exact e.trans_eq (Finset.sum_congr rfl fun j _ => average_term _ _ _ _ j)

-- Partition the fifteen indices into the three orbits of addition by 3.
private def orbit (r : Fin 3) (j : Fin 5) : Fin 15 :=
  ⟨r.val + 3 * j.val, by omega⟩

private def partition : Fin 3 × Fin 5 ≃ Fin 15 where
  toFun p := orbit p.1 p.2
  invFun i := (⟨i.val % 3, by omega⟩, ⟨i.val / 3, by omega⟩)
  left_inv := by intro p; ext <;> simp only [orbit] <;> omega
  right_inv := by intro i; ext; simp only [orbit]; omega

private lemma test_bound {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
    {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
    (h₂ : ∀ i, D (y i) (y (i + 2)) = 1) (s : Fin 15 → ℝ) :
    0 ≤ ∑ i, (diag t i * s i ^ 2 - goldenRatio * weight t i * s i * s (i + 3)) := by
  have next : ∀ r j, orbit r (j + 1) = orbit r j + 3 := by decide
  have prev : ∀ r j, orbit r (j - 1) = orbit r j - 3 := by decide
  rw [← Equiv.sum_comp partition, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro r _
  have h := average (diag t ∘ orbit r) (weight t ∘ orbit r) (s ∘ orbit r)
    (form_nonneg _ _ (y ∘ orbit r) (fun _ => diag_pos ht _) (fun _ => w_pos ht _)
      (by
        intro j
        simp only [Function.comp_apply, next]
        exact step_det ht h₁ h₂ _)
      (by
        intro v j
        simp only [H, Function.comp_apply, prev, next]
        exact recurrence ht h₁ h₂ v _))
  simp only [Function.comp_apply, next] at h
  exact h

-- The minimum of the two adjacent determinants controls both ratios.
private noncomputable def amp (t : Fin 15 → ℝ) (i : Fin 15) :=
  min (t (i - 1)) (t i)

private noncomputable def L (t : Fin 15 → ℝ) (i : Fin 15) := amp t i / t (i - 1)
private noncomputable def R (t : Fin 15 → ℝ) (i : Fin 15) := amp t i / t i

private noncomputable def energy (t : Fin 15 → ℝ) (i : Fin 15) :=
  weight t i * (goldenRatio * amp t i * amp t (i + 3) -
    amp t i ^ 2 / t i - amp t (i + 3) ^ 2 / t (i + 2))

private lemma ratio_bound {u v : ℝ} (hu : u ≤ 1 / goldenRatio) (hv : v ≤ 1 / goldenRatio) :
    1 - u * v ≤ goldenRatio * (goldenRatio - u - v) := by
  have e : 1 / goldenRatio = goldenRatio - 1 := by
    rw [div_eq_iff goldenRatio_pos.ne']
    linarith only [goldenRatio_sq]
  have a : 1 ≤ goldenRatio - u := by linarith only [hu, e]
  have b : 1 ≤ goldenRatio - v := by linarith only [hv, e]
  linarith only [one_le_mul_of_one_le_of_one_le a b, goldenRatio_sq]

private lemma edge_bound {a b m s t : ℝ} (hs : goldenRatio ≤ s) (ht : goldenRatio ≤ t)
    (ha : s ≤ a) (hb : t ≤ b) (hm : goldenRatio ≤ m) :
    s / a * (t / b) * (m / goldenRatio) ≤
      m / (a * b - 1) * (goldenRatio * s * t - s ^ 2 / a - t ^ 2 / b) := by
  have hp := goldenRatio_pos
  have sp := hp.trans_le hs
  have tp := hp.trans_le ht
  have ap := sp.trans_le ha
  have bp := tp.trans_le hb
  have mp := hp.trans_le hm
  have gp := gap (hs.trans ha) (ht.trans hb)
  let u := s / a / t
  let v := t / b / s
  have hu : u ≤ 1 / goldenRatio :=
    div_le_div₀ zero_le_one ((div_le_one ap).mpr ha) hp ht
  have hv : v ≤ 1 / goldenRatio :=
    div_le_div₀ zero_le_one ((div_le_one bp).mpr hb) hp hs
  let k := m * s * t / ((a * b - 1) * goldenRatio)
  have kp : 0 < k := by unfold k; positivity
  calc
    _ = k * (1 - u * v) := by
      unfold k u v
      field_simp
    _ ≤ k * (goldenRatio * (goldenRatio - u - v)) :=
      mul_le_mul_of_nonneg_left (ratio_bound hu hv) kp.le
    _ = _ := by
      unfold k u v
      field_simp

section
variable {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
include ht

private lemma amp_bound (i : Fin 15) : goldenRatio ≤ amp t i := le_min (ht _) (ht _)

private lemma ratios (i : Fin 15) : L t i ≤ 1 ∧ R t i ≤ 1 ∧ L t i * R t i = L t i + R t i - 1 := by
  refine ⟨(div_le_one (t_pos ht _)).mpr (min_le_left _ _),
    (div_le_one (t_pos ht _)).mpr (min_le_right _ _), ?_⟩
  unfold L R amp
  rcases le_total (t (i - 1)) (t i) with h | h
  · rw [min_eq_left h, div_self (t_pos ht _).ne']
    ring
  · rw [min_eq_right h, div_self (t_pos ht _).ne']
    ring

private lemma energy_bound (i : Fin 15) :
    R t i * L t (i + 3) * (t (i + 1) / goldenRatio) ≤ energy t i := by
  have e := edge_bound (amp_bound ht i) (amp_bound ht (i + 3))
    (show amp t i ≤ t i from min_le_right _ _)
    (show amp t (i + 3) ≤ t (i + 3 - 1) from min_le_left _ _) (ht (i + 1))
  unfold R L energy weight
  rw [show i + 3 - 1 = i + 2 by omega] at e ⊢
  exact e

private lemma cross_bound :
    ∑ i, L t i * R t i ≤ ∑ i, R t i * L t (i + 3) := by
  calc
    _ = ∑ i, (L t i * R t i + L t (i + 3) - L t i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, shift (L t) 3, add_sub_cancel_right]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have e := mul_nonneg (sub_nonneg.mpr (ratios ht i).2.1)
        (sub_nonneg.mpr (ratios ht (i + 3)).1)
      linarith only [e, (ratios ht i).2.2]

end

private lemma energy_sum {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
    {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
    (h₂ : ∀ i, D (y i) (y (i + 2)) = 1) :
    ∑ i, energy t i ≤ ∑ i, L t i * R t i := by
  let incoming (i : Fin 15) := weight t (i - 3) / t (i - 1) * amp t i ^ 2
  apply sub_nonneg.mp
  calc
    0 ≤ _ := test_bound ht h₁ h₂ (amp t)
    _ = ∑ i, (L t i * R t i - energy t i + (incoming i - incoming (i + 3))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold L R energy diag incoming
      rw [add_sub_cancel_right, show i + 3 - 1 = i + 2 by omega]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        shift incoming 3, sub_self, add_zero]

private lemma rigidity (y : Fin 15 → ℝ × ℝ)
    (near : ∀ i, D (y i) (y (i + 2)) = 1)
    (lower : ∀ i, goldenRatio ≤ D (y i) (y (i + 1))) :
    ∀ i, D (y i) (y (i + 1)) = goldenRatio := by
  let t (i : Fin 15) := D (y i) (y (i + 1))
  have ht : ∀ i, goldenRatio ≤ t i := lower
  let cross (i : Fin 15) := R t i * L t (i + 3)
  have cp (i) : 0 < cross i :=
    mul_pos (div_pos (goldenRatio_pos.trans_le (amp_bound ht i)) (t_pos ht _))
      (div_pos (goldenRatio_pos.trans_le (amp_bound ht (i + 3))) (t_pos ht _))
  have upper : ∑ i, energy t i ≤ ∑ i, cross i :=
    (energy_sum ht (y := y) (fun _ => rfl) near).trans (cross_bound ht)
  have le (i) : cross i ≤ energy t i :=
    (le_mul_of_one_le_right (cp i).le ((one_le_div goldenRatio_pos).mpr (ht (i + 1)))).trans
      (energy_bound ht i)
  -- Equality of the sums forces equality at every edge.
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => le i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => le i) upper)
  intro i
  apply le_antisymm _ (ht i)
  by_contra! h
  have hrat : 1 < t (i - 1 + 1) / goldenRatio := by
    rw [sub_add_cancel]
    exact (one_lt_div goldenRatio_pos).mpr h
  have strict : cross (i - 1) < energy t (i - 1) :=
    (lt_mul_of_one_lt_right (cp (i - 1)) hrat).trans_le (energy_bound ht _)
  exact strict.ne (eq _ (Finset.mem_univ _))

end Fifteen

open Fifteen

theorem r1h3 : OMA.R_mo_311964_R1.H3 := by
  intro A hA
  obtain ⟨hn, e, he, least⟩ := hA
  have best := least reg15 reg_near _ reg_max
  have near (i) : D (starCols A i) (starCols A (i + 2)) = 1 := by
    rw [star_near]
    exact hn _ (near_mem i)
  have lower (i) : goldenRatio ≤ D (starCols A i) (starCols A (i + 1)) := by
    have h : pluckerCoordinate A (chord i 1) ≤ -goldenRatio :=
      (he.2 ⟨_, far_mem i, rfl⟩).trans best
    rw [star_far]
    exact le_neg.mpr h
  refine ⟨-goldenRatio, ?_⟩
  intro p hp
  obtain ⟨i, rfl⟩ := far_cover p hp
  have eq := rigidity (starCols A) near lower i
  rw [star_far] at eq
  exact neg_eq_iff_eq_neg.mp eq


theorem OMA.solution : OMA.R_mo_311964_R2.H2 := by
  intro d hd A hA
  by_cases large : 8 ≤ d
  · exact False.elim (large_no_minimizer d large A hA)
  have hcases : d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact r1h1 A hA
  · exact r1h2 A hA
  · exact r1h3 A hA
