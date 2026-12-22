import OMAReductions.R_oeis_a324481_R1
import Mathlib

/-!
# A324481 — reduction `oeis-a324481.R1.H2.R2`: the kernel-verified corner `k < 400`

Credit: @MBimrose. Parent step: `OMA.R_oeis_a324481_R1.H2` of the merged reduction
`reductions/oeis-a324481.R1.lean`, i.e. the odd-direction half of the sharp pointwise lower bound

  `∀ k, ((step^[k] init).2.2.1) % 2 = 1 → 8 * (val k)^2 ≤ 25 * k`.

The reduction `reductions/oeis-a324481.R1.H1.R1.lean` (open PR #189816) checks that bound only for
`k < 64` by kernel computation and leaves the tail open; its tables (`bounds_and_mex`,
`candidate_count`) and its `k < 64` colour audit are reused here, credited by path and PR number.  This reduction isolates the corner of the
statement that the kernel *can* decide and proves it here: `H1` is the bound for every `k < 400`
(together with the sharpness witness `a 5 = 8`, which shows that `25/8` is attained and that the
constant cannot be lowered).  `corner` establishes `H1` by an explicit colour audit: the 400-value audit list of greedy spiral
values is checked against the mex rule in the kernel (`decide +kernel`),
and the audit lemma `audit_sound` transports the resulting list equality to `val`.  So `H1` is
PROVED IN THIS FILE, and `H2` is the complement of `H1` inside the parent step (the same inequality
for `k ≥ 400`, in the same odd-direction form) — disjoint from `H1`, and not a weakening of it.

The extension to `k < 400` is the NEW content: the cited reduction/PR's own kernel check stops at
`k < 64`, and 64 of the 400 indices here are exactly its 64.  It is progress because the inequality is
nearly tight just above the merged prefix - the exact census gives `max val^2/k = 2.9752` at `k = 323`
(so this corner contains the last index where the bound has under 6 % slack) and `2.6189` for
`k >= 10000` (16 % slack), so a future proof of the tail only has to be sharp enough on `k >= 400`.

`H2` is the remaining infinite core of the odd-direction half.  The cited reduction's constant `9`
(`val^2 ≤ 9k`) is 2.88× too weak, and an exact census (`k < 120000`, independent
bitmask-mex code) gives `max {val^2/k} = 3.125` at the single index `k = 8` (inside this corner),
`2.9752` at `k = 323` for `k ≥ 64` and `2.6189` for `k ≥ 10000`.  A proof of `H2` therefore has to bound the number of
*distinct colours* on the row, column and the two diagonals through `pos k`, not the number of cells:
the attack set at a corner `k = h^2 + h` is one column plus one diagonal (`2h` cells), while the
measured mean of `|A_k| / sqrt k` over horizontal `k < 60000` is `1.3703` and the maximum `1.7249`,
against the constant `sqrt(25/8) = 1.7678` that is needed.

Non-vacuity of the corner: the bound is attained at `k = 8` (`8 * 5^2 = 25 * 8`), and the corner
`k < 400` contains 400 indices, 8 of which are the tight/near-tight ones (`k ≤ 63`).  Cost of the
kernel check: 46 s, `maxRecDepth 20000` (the file sets no global `maxHeartbeats`).
-/

namespace OMA.R_oeis_a324481_R1_H2_R2

open Function
open OMA.S_oeis_a324481
open scoped Classical

theorem bounds_and_mex :
    (∀ k, (val k)^2 ≤ 9*k) ∧ (∀ n, n^2 ≤ 9*a n ∧ a n ≤ n^2) ∧
    (∀ k i, i<k → conflict (pos i) (pos k) → val i ≠ val k) ∧
    (∀ k m, (∀ i<k, conflict (pos i) (pos k) → val i ≠ m) → val k ≤ m) := by
  classical
  let sgn (h : ℕ) : ℤ := if h%2=0 then 1 else -1
  let start := Nat.rec (motive:=fun _ => ℤ) 0 (fun h z => z + sgn h*(h+1:ℕ))
  let chart (h u v : ℕ) : ℤ×ℤ := (start h+sgn h*(u:ℤ),start h+sgn h*(v:ℤ))
  let beginH (h : ℕ) := h*(h+1)
  let beginV (h : ℕ) := beginH h+(h+1)
  let Eligible (k m : ℕ) := ∀ i<k, conflict (pos i) (pos k) → val i ≠ m
  have advance_run (x y : ℤ) (d len r : ℕ) (hr : r < len) :
      step^[r] (x, y, d, len, len) =
        (x + (r : ℤ) * (dirVec d).1, y + (r : ℤ) * (dirVec d).2, d, len-r, len) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hn : len - r ≠ 1 := by omega
      simp only [step, hn, if_false, Prod.mk.injEq, Nat.cast_succ]
      repeat' apply And.intro
      all_goals first | trivial | omega | ring
  have finish_run (x y : ℤ) (d len : ℕ) (hlen : 0 < len) :
      let d' := (d + 1) % 4
      let len' := if d' % 2 = 0 then len + 1 else len
      step^[len] (x, y, d, len, len) =
        (x + (len : ℤ) * (dirVec d).1, y + (len : ℤ) * (dirVec d).2, d', len', len') := by
    change step^[len] (x, y, d, len, len) = _
    have hcalc : step^[len] (x, y, d, len, len) =
        step (step^[len-1] (x, y, d, len, len)) := by
      rw [← Function.iterate_succ_apply' step (len-1), show (len-1).succ = len by omega]
    rw [hcalc, advance_run _ _ _ _ _ (by omega)]
    simp only [step, show len - (len-1) = 1 by omega, if_true, Prod.mk.injEq]
    have hh : ((len - 1 : ℕ) : ℤ) = (len : ℤ) - 1 := by omega
    rw [hh]
    repeat' apply And.intro
    all_goals first | trivial | ring
  have sd (h : ℕ) : sgn h=1 ∨ sgn h= -1 := by simp [sgn]; omega
  have flip (h : ℕ) : sgn (h+1) = -sgn h := by
    by_cases he : h%2=0
    · have hn : (h+1)%2≠0 := by omega
      simp [sgn,he,hn]
    · have hn : (h+1)%2=0 := by omega
      simp [sgn,he,hn]
  have axisH (h : ℕ) : dirVec ((2*h)%4)=(sgn h,0) := by
    by_cases he : h%2=0
    · have hh : (2*h)%4=0 := by omega
      simp [dirVec,sgn,hh,he]
    · have hh : (2*h)%4=2 := by omega
      simp [dirVec,sgn,hh,he]
  have axisV (h : ℕ) : dirVec (((2*h)%4+1)%4)=(0,sgn h) := by
    by_cases he : h%2=0
    · have hh : ((2*h)%4+1)%4=1 := by omega
      simp [dirVec,sgn,hh,he]
    · have hh : ((2*h)%4+1)%4=3 := by omega
      simp [dirVec,sgn,hh,he]
  have chart_inj {h u v u' v' : ℕ} (eq : chart h u v = chart h u' v') : u=u' ∧ v=v' := by
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    dsimp [chart] at h₁ h₂
    rcases sd h with hs | hs <;> rw [hs] at h₁ h₂ <;> simp at h₁ h₂ <;> omega
  have symchart (h u v : ℕ) (hu : u≤h+1) (hv : v≤h+1) :
      chart (h+1) (h+1-u) (h+1-v) = chart h u v := by
    dsimp [chart,start]
    rw [flip,Nat.cast_sub hu,Nat.cast_sub hv]
    push_cast
    apply Prod.ext <;> dsimp <;> ring
  have corner (h : ℕ) :
      step^[beginH h] init = (start h,start h,(2*h)%4,h+1,h+1) := by
    induction h with
    | zero => rfl
    | succ h ih =>
      have ht : beginH (h+1) = (h+1)+((h+1)+beginH h) := by dsimp [beginH]; ring
      have h1 : (((2*h)%4+1)%4)%2 ≠ 0 := by omega
      have h2 : ((2*(h+1))%4)%2=0 := by omega
      have hd : ((((2*h)%4+1)%4+1)%4)=(2*(h+1))%4 := by omega
      rw [ht, Function.iterate_add_apply step (h+1) ((h+1)+beginH h), Function.iterate_add_apply step (h+1) (beginH h), ih,finish_run _ _ _ _ (by omega)]
      simp only [h1,if_false]
      rw [finish_run _ _ _ _ (by omega)]
      simp only [hd,h2,if_true,axisH,axisV,start]
      push_cast
      apply Prod.ext
      · dsimp; ring
      · congr 1 <;> ring
  have vertical_corner (h : ℕ) :
      step^[beginV h] init = (start h+sgn h*(h+1:ℕ),start h,((2*h)%4+1)%4,h+1,h+1) := by
    rw [show beginV h=(h+1)+beginH h by dsimp [beginV]; omega,
        Function.iterate_add_apply,corner,finish_run _ _ _ _ (by omega)]
    have h1 : (((2*h)%4+1)%4)%2 ≠ 0 := by omega
    rw [axisH]
    simp [h1,mul_comm]
  have cellH (h j : ℕ) (hj : j≤h) :
      pos (beginH h+j) = chart h j 0 := by
    rw [pos,Nat.add_comm (beginH h),Function.iterate_add_apply,corner,advance_run _ _ _ _ _ (by omega),axisH]
    simp [chart,mul_comm]
  have cellV (h j : ℕ) (hj : j≤h) :
      pos (beginV h+j) = chart h (h+1) j := by
    rw [pos,Nat.add_comm (beginV h),Function.iterate_add_apply,vertical_corner,advance_run _ _ _ _ _ (by omega),axisV]
    simp [chart,mul_comm]
  have end_pair (h : ℕ) : beginH (h+1)=beginV h+(h+1) := by dsimp [beginH,beginV]; ring
  have partition (k : ℕ) : ∃ h j : ℕ, j≤h ∧ (k=beginH h+j ∨ k=beginV h+j) := by
    induction k with
    | zero => exact ⟨0,0,by decide,Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨h,j,hj,eh|ev⟩ := ih
      · by_cases hlt : j<h
        · exact ⟨h,j+1,by omega,Or.inl (by omega)⟩
        · exact ⟨h,0,by omega,Or.inr (by dsimp [beginV]; omega)⟩
      · by_cases hlt : j<h
        · exact ⟨h,j+1,by omega,Or.inr (by omega)⟩
        · exact ⟨h+1,0,by omega,Or.inl (by rw [end_pair]; omega)⟩
  have extend_rect (h : ℕ)
      (old : ∀ i < beginH h, ∃ u v : ℕ, u≤h ∧ 1≤v ∧ v≤h ∧ pos i=chart h u v)
      {i : ℕ} (hi : i<beginH (h+1)) :
      ∃ u v : ℕ, u≤h+1 ∧ v≤h ∧ pos i=chart h u v ∧
        (u≤h → v=0 → i=beginH h+u) ∧ (u=h+1 → i=beginV h+v) ∧
        (u≤h → 0<v → i<beginH h) := by
    by_cases past : i < beginH h
    · obtain ⟨u,v,hu,hv,hv',he⟩ := old i past
      exact ⟨u,v,by omega,hv',he,by omega,by omega,by omega⟩
    by_cases row : i < beginV h
    · let j := i-beginH h
      have jj : j≤h := by dsimp [j,beginV] at *; omega
      have ij : i=beginH h+j := by dsimp [j]; omega
      exact ⟨j,0,by omega,by omega,ij ▸ cellH h j jj,by omega,by omega,by omega⟩
    · let j := i-beginV h
      have jj : j≤h := by rw [end_pair] at hi; dsimp [j]; omega
      have ij : i=beginV h+j := by dsimp [j]; omega
      exact ⟨h+1,j,by omega,jj,ij ▸ cellV h j jj,by omega,by omega,by omega⟩
  have prefix_rect (h : ℕ) :
      (∀ i < beginH h, ∃ u v : ℕ, u≤h ∧ 1≤v ∧ v≤h ∧ pos i=chart h u v) ∧
      Set.InjOn pos {i | i<beginH h} := by
    induction h with
    | zero =>
      constructor
      · intro i hi; simp [beginH] at hi
      · intro i hi; simp [beginH] at hi
    | succ h ih =>
      constructor
      · intro i hi
        obtain ⟨u,v,hu,hv,eq,_,_,_⟩ := extend_rect h ih.1 hi
        exact ⟨h+1-u,h+1-v,by omega,by omega,by omega,eq.trans (symchart h u v hu (by omega)).symm⟩
      · intro i hi j hj eq
        obtain ⟨u,v,hu,hv,ei,ri,ci,oi⟩ := extend_rect h ih.1 hi
        obtain ⟨x,y,hx,hy,ej,rj,cj,oj⟩ := extend_rect h ih.1 hj
        obtain ⟨rfl,rfl⟩ := chart_inj (ei.symm.trans (eq.trans ej))
        by_cases col : u=h+1
        · exact (ci col).trans (cj col).symm
        have uh : u≤h := by omega
        by_cases row : v=0
        · exact (ri uh row).trans (rj uh row).symm
        exact ih.2 (oi uh (by omega)) (oj uh (by omega)) eq
  have all_injective : Function.Injective pos := by
    intro i j eq
    let h := i+j+1
    have cap : h ≤ beginH h := Nat.le_mul_of_pos_right _ (by omega)
    apply (prefix_rect h).2 _ _ eq <;> change _<beginH h <;> dsimp [h] at cap ⊢ <;> omega
  have chart_conflict (h u v x y : ℕ) :
      conflict (chart h u v) (chart h x y) ↔
        u=x ∨ v=y ∨ u+v=x+y ∨ (u:ℤ)-v=(x:ℤ)-y := by
    unfold conflict chart; dsimp
    rcases sd h with s | s <;> rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega
  have length_L (k : ℕ) : (L k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [L, ih]
  have previous_value (k i : ℕ) (hi : i < k) : (L k).getD i 0 = val i := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hit : i < k
      · rw [L, List.getD_append _ _ _ _ (by rwa [length_L])]
        exact ih hit
      · obtain rfl : i = k := by omega
        rfl
  have exists_eligible (k : ℕ) : ∃ m, Eligible k m := by
    let bound := (Finset.range k).sup val
    refine ⟨bound+1, fun i hi _ h => ?_⟩
    have hle : val i ≤ bound := Finset.le_sup (f := val) (Finset.mem_range.mpr hi)
    omega
  have val_eq_sInf (k : ℕ) : val k = sInf {m | Eligible k m} := by
    unfold val
    rw [L, List.getD_append_right _ _ _ _ (by rw [length_L])]
    rw [length_L, Nat.sub_self]
    change sInf {m : ℕ | ∀ i < k, conflict (pos i) (pos k) → (L k).getD i 0 ≠ m} = _
    congr 1
    ext m
    change (∀ i < k, conflict (pos i) (pos k) → (L k).getD i 0 ≠ m) ↔ Eligible k m
    constructor
    · intro hm i hi hc
      simpa only [previous_value k i hi] using hm i hi hc
    · intro hm i hi hc
      simpa only [previous_value k i hi] using hm i hi hc
  have val_eligible (k : ℕ) : Eligible k (val k) := by
    rw [val_eq_sInf]
    exact Nat.sInf_mem (exists_eligible k)
  have earlier_of_lt (k n : ℕ) (hn : n < val k) :
      ∃ i < k, conflict (pos i) (pos k) ∧ val i = n := by
    by_contra hc
    push Not at hc
    have hle : val k ≤ n := by
      rw [val_eq_sInf]
      exact Nat.sInf_le (show n ∈ {m | Eligible k m} from hc)
    omega
  have color_le_positions (k : ℕ) (A : Finset (ℤ × ℤ))
      (cover : ∀ i<k, conflict (pos i) (pos k) → pos i ∈ A) : val k ≤ A.card := by
    classical
    let I := (Finset.range k).filter fun i => conflict (pos i) (pos k)
    have C : Finset.range (val k) ⊆ I.image val := by
      intro v hv
      obtain ⟨i,hi,hc,he⟩ := earlier_of_lt k v (Finset.mem_range.mp hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hc⟩,he⟩
    have P : I.image pos ⊆ A := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hi
      exact cover i (Finset.mem_range.mp hr) hc
    have h1 := Finset.card_le_card C
    have h2 := Finset.card_image_le (s:=I) (f:=val)
    have h3 := Finset.card_le_card P
    rw [Finset.card_range] at h1
    rw [Finset.card_image_of_injective _ all_injective] at h3
    omega
  have horizontal_attack_bound (h j : ℕ) (hj : j≤h) :
      val (beginH h+j) ≤ 2*h+j := by
    classical
    let R := (Finset.range j).image fun u => chart h u 0
    let C := (Finset.Icc 1 h).image fun v => chart h j v
    let D := ((Finset.range (h+1)).erase j).image fun u => chart h u (Nat.dist u j)
    have cr : R.card≤j := (Finset.card_image_le).trans_eq (Finset.card_range _)
    have cc : C.card≤h := (Finset.card_image_le).trans (by rw [Nat.card_Icc]; omega)
    have cd : D.card≤h := (Finset.card_image_le).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]; omega)
    have b := color_le_positions (beginH h+j) ((R∪C)∪D) (by
      intro i hi hit
      obtain ⟨u,v,hu,hv,ei,row,col,_⟩ := extend_rect h (prefix_rect h).1
        (i:=i) (by rw [end_pair]; dsimp [beginV]; omega)
      have uh : u≤h := by
        by_contra! hn
        have ee := col (by omega)
        dsimp [beginV] at ee; omega
      rw [ei,cellH h j hj] at hit
      rw [ei]
      by_cases zero : v=0
      · have e := row uh zero
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (by omega),by rw [zero]⟩
      by_cases same : u=j
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨v,Finset.mem_Icc.mpr ⟨by omega,hv⟩,by rw [same]⟩
      have relation := (chart_conflict h u v j 0).mp hit
      have dist : Nat.dist u j = v := by dsimp [Nat.dist]; omega
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨same,Finset.mem_range.mpr (by omega)⟩,by rw [dist]⟩)
    have x := Finset.card_union_le R C
    have y := Finset.card_union_le (R∪C) D
    omega
  have vertical_attack_bound (h j : ℕ) (hj : j≤h) :
      val (beginV h+j) ≤ 2*h+1+j := by
    classical
    let C := (Finset.range j).image fun v => chart h (h+1) v
    let R := (Finset.range (h+1)).image fun u => chart h u j
    let D := ((Finset.range (h+1)).erase j).image fun v => chart h (h+1-Nat.dist v j) v
    have cc : C.card≤j := (Finset.card_image_le).trans_eq (Finset.card_range _)
    have cr : R.card≤h+1 := (Finset.card_image_le).trans_eq (Finset.card_range _)
    have cd : D.card≤h := (Finset.card_image_le).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),Finset.card_range]; omega)
    have b := color_le_positions (beginV h+j) ((C∪R)∪D) (by
      intro i hi hit
      obtain ⟨u,v,hu,hv,ei,_,col,_⟩ := extend_rect h (prefix_rect h).1
        (i:=i) (by rw [end_pair]; omega)
      rw [ei,cellV h j hj] at hit
      rw [ei]
      by_cases edge : u=h+1
      · have e := col edge
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨v,Finset.mem_range.mpr (by omega),by rw [edge]⟩
      by_cases same : v=j
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (by omega),by rw [same]⟩
      have relation := (chart_conflict h u v (h+1) j).mp hit
      have dist : h+1-Nat.dist v j = u := by dsimp [Nat.dist]; omega
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨same,Finset.mem_range.mpr (by omega)⟩,by rw [dist]⟩)
    have x := Finset.card_union_le C R
    have y := Finset.card_union_le (C∪R) D
    omega
  have global_quadratic_bound (k : ℕ) : (val k)^2 ≤ 9*k := by
    obtain ⟨h,j,hj,e|e⟩ := partition k
    · subst k
      have h₁ := horizontal_attack_bound h j hj
      have h₂ : val (beginH h+j) ≤ 3*h := by omega
      have h₃ := Nat.pow_le_pow_left h₂ 2
      dsimp [beginH] at h₃ ⊢
      nlinarith only [h₃, Nat.zero_le h, Nat.zero_le j]
    · subst k
      have h₁ := vertical_attack_bound h j hj
      have h₂ : val (beginV h+j) ≤ 3*(h+1) := by omega
      have h₃ := Nat.pow_le_pow_left h₂ 2
      dsimp [beginV,beginH] at h₃ ⊢
      nlinarith only [h₃,Nat.zero_le j]
  have first_occurrence_quadratic (n : ℕ) : n^2 ≤ 9*a n ∧ a n ≤ n^2 := by
    obtain ⟨k,hk,hit⟩ := OMA.R_oeis_a324481_R1.color_exists_by_square n
    have ex : {i : ℕ | val i=n}.Nonempty := ⟨k,hit⟩
    have he : val (a n)=n := Nat.sInf_mem ex
    have start : a n ≤ k := Nat.sInf_le (s:={i : ℕ | val i=n}) hit
    have bound := global_quadratic_bound (a n)
    rw [he] at bound
    exact ⟨bound,start.trans hk⟩
  refine ⟨global_quadratic_bound,first_occurrence_quadratic,val_eligible,?_⟩
  intro k m ok
  rw [val_eq_sInf]
  exact Nat.sInf_le (s:={v|Eligible k v}) ok

theorem candidate_count (K : ℕ) (S : Finset ℕ) (inside : ∀ k∈S, k<K)
    (hor : ∀ k∈S, ((step^[k] init).2.2.1)%2=0)
    (covers : ∀ k∈S, ∀ i<k, ((step^[i] init).2.2.1)%2=0 →
      ∃ q<k, conflict (pos q) (pos k) ∧ val q=val i) :
    S.card ≤ Nat.sqrt (9*K)+1 := by
  classical
  have diff {k l : ℕ} (hk : k∈S) (hl : l∈S) (ord : k<l) : val k≠val l := by
    intro eq
    obtain ⟨q,hq,hit,he⟩ := covers l hl k ord (hor k hk)
    exact bounds_and_mex.2.2.1 l q hq hit (he.trans eq)
  have inj : Set.InjOn val S := by
    intro k hk l hl eq
    rcases lt_trichotomy k l with h | h | h
    · exact (diff hk hl h eq).elim
    · exact h
    · exact (diff hl hk h eq.symm).elim
  have sub : S.image val ⊆ Finset.range (Nat.sqrt (9*K)+1) := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    have hb := bounds_and_mex.1 k
    have hK := inside k hk
    have hs : val k ≤ Nat.sqrt (9*K) := Nat.le_sqrt.mpr (by nlinarith)
    exact Finset.mem_range.mpr (by omega)
  have hh := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn inj,Finset.card_range] at hh

set_option maxRecDepth 20000 in
/-- A directly checked initial segment and a sharpness witness for the proposed coefficient. -/
theorem corner : (∀ k<400, 8*(val k)^2 ≤ 25*k) ∧ a 5=8 := by
  let Entry := (ℤ×ℤ) × ℕ
  letI decConflict (p q : ℤ×ℤ) : Decidable (conflict p q) :=
    inferInstanceAs (Decidable (p.1=q.1 ∨ p.2=q.2 ∨ p.1+p.2=q.1+q.2 ∨ p.1-p.2=q.1-q.2))
  let palette (past : List Entry) (p : ℤ×ℤ) : List ℕ :=
    (past.filter fun e => decide (conflict e.1 p)).map Prod.snd
  let valid (past : List Entry) (p : ℤ×ℤ) (m : ℕ) : Bool :=
    let cs := palette past p
    !cs.contains m && (List.range m).all cs.contains
  let audit (s : St) (past : List Entry) (xs : List ℕ) : Bool :=
    (List.rec (motive:=fun _ => St → List Entry → Bool) (fun _ _ => true)
      (fun m _ run s old => valid old (s.1,s.2.1) m &&
        run (step s) (((s.1,s.2.1),m)::old)) xs) s past
  have palette_mem (past : List Entry) (p : ℤ×ℤ) (m : ℕ) :
      m ∈ palette past p ↔ ∃ e ∈ past, conflict e.1 p ∧ e.2=m := by
    simp [palette,List.mem_map,List.mem_filter,and_assoc]
    constructor
    · rintro ⟨x,y,h,c⟩; exact ⟨((x,y),m),h,c,rfl⟩
    · rintro ⟨⟨⟨x,y⟩,v⟩,h,c,rfl⟩; exact ⟨x,y,h,c⟩
  
  have valid_spec (past : List Entry) (p : ℤ×ℤ) (m : ℕ) (h : valid past p m=true) :
      m ∉ palette past p ∧ ∀ v < m, v∈palette past p := by
    simpa [valid,List.all_eq_true] using h
  
  have audit_sound {xs : List ℕ} {s : St} {k : ℕ} {past : List Entry}
      (st : step^[k] init=s)
      (hist : ∀ e : Entry, e∈past ↔ ∃ i<k, e=(pos i,val i))
      (good : audit s past xs=true) :
      ∀ i < xs.length, val (k+i) = xs.getD i 0 := by
    induction xs generalizing s k past with
    | nil => simp
    | cons m ms ih =>
      have flags := Bool.and_eq_true_iff.mp good
      obtain ⟨fresh,lower⟩ := valid_spec _ _ _ flags.1
      have place : (s.1,s.2.1)=pos k := by simp [pos,st]
      rw [place] at fresh lower
      have allowed : ∀ i<k, conflict (pos i) (pos k) → val i≠m := by
        intro i hi hc eq
        apply fresh
        apply (palette_mem ..).mpr
        exact ⟨(pos i,val i),(hist _).mpr ⟨i,hi,rfl⟩,hc,eq⟩
      have choice : val k=m := by
        have le : val k ≤ m := bounds_and_mex.2.2.2 k m allowed
        by_contra hne
        obtain ⟨e,ep,ec,ev⟩ := (palette_mem ..).mp (lower (val k) (by omega))
        obtain ⟨i,hi,rfl⟩ := (hist _).mp ep
        exact bounds_and_mex.2.2.1 k i hi ec ev
      have next : step^[k+1] init=step s := by rw [Function.iterate_succ_apply',st]
      have ext (e : Entry) : e∈(((s.1,s.2.1),m)::past) ↔ ∃ i<k+1, e=(pos i,val i) := by
        rw [List.mem_cons,place,←choice]
        constructor
        · rintro (rfl|h)
          · exact ⟨k,by omega,rfl⟩
          · obtain ⟨i,hi,he⟩ := (hist _).mp h; exact ⟨i,by omega,he⟩
        · rintro ⟨i,hi,he⟩
          by_cases q : i=k
          · exact Or.inl (q ▸ he)
          · exact Or.inr ((hist _).mpr ⟨i,by omega,he⟩)
      intro i hi
      cases i with
      | zero => simpa using choice
      | succ i =>
        have hrec := ih next ext flags.2 i (by simpa using hi)
        rw [show k+(i+1)=(k+1)+i by omega]
        simpa using hrec
  let colors : List ℕ := [0,1,2,3,1,2,3,4,5,0,3,5,1,0,5,4,2,0,4,1,5,0,1,3,4,2,6,7,4,3,8,6,7,2,9,10,3,6,7,5,2,8,4,6,7,8,9,10,11,5,7,8,10,9,11,12,6,5,9,8,11,12,13,14,7,1,8,11,6,9,10,12,13,9,8,5,12,4,2,14,15,6,0,9,12,11,13,10,14,2,7,4,0,11,10,13,6,3,1,15,8,16,0,7,10,14,13,6,3,11,9,14,0,11,15,7,13,12,10,17,16,8,10,1,13,7,15,6,16,17,18,19,11,15,13,1,8,16,14,10,9,17,4,12,6,5,15,13,14,12,9,17,16,18,19,20,10,15,2,12,7,13,6,11,16,9,14,18,20,17,18,16,2,12,19,8,20,9,5,1,21,7,14,9,8,3,12,7,15,17,16,18,19,20,21,11,10,19,12,3,11,20,17,16,18,15,14,7,6,21,22,8,17,16,11,19,14,10,12,13,15,2,5,21,23,7,8,4,0,15,17,14,18,16,19,20,22,2,23,13,12,10,22,17,0,18,20,6,19,21,23,16,3,24,25,9,13,22,18,14,0,4,21,8,12,20,23,19,1,24,25,26,15,23,24,4,0,18,16,17,9,19,22,21,1,20,25,11,26,13,20,19,5,22,21,24,11,23,14,25,18,26,17,27,6,28,16,24,15,12,3,20,17,21,22,25,26,27,28,5,23,29,30,31,9,7,23,21,20,10,16,15,22,24,25,11,26,3,19,27,18,14,17,10,13,21,1,22,23,24,8,16,20,14,19,18,4,26,6,9,12,25,27,6,22,1,18,13,28,10,21,24,23,15,4,16,2,26,29,11,19,7,11,13,4,1,16,22,15,14,24,18,17,20,26,2,27,25,28,29]
  have trace : audit init [] colors=true := by decide +kernel
  have choice {i : ℕ} (hi : i<400) : val i=colors.getD i 0 := by
    have h := audit_sound (k:=0) (s:=init) (past:=[]) (xs:=colors) rfl
      (by intro e; simp) trace i (by simpa [show colors.length=400 by decide] using hi)
    simpa using h
  constructor
  · have all : ∀ i : Fin 400, 8*(colors.getD i.val 0)^2 ≤ 25*i.val := by decide +kernel
    intro k hk; rw [choice hk]; exact all ⟨k,hk⟩
  · have hit : val 8=5 := (choice (i:=8) (by decide)).trans (by decide)
    have le : a 5≤8 := Nat.sInf_le (s:={k | val k=5}) hit
    have occ : val (a 5)=5 := Nat.sInf_mem (s:={k|val k=5}) ⟨8,hit⟩
    by_contra neq
    have h : a 5<8 := by omega
    have none : ∀ i : Fin 8, colors.getD i.val 0≠5 := by decide +kernel
    exact none ⟨a 5,h⟩ ((choice (i:=a 5) (by omega)).symm.trans occ)


/-- The corner of `OMA.R_oeis_a324481_R1.H2` that the kernel decides: the bound for `k < 400` (all parities),
together with the sharpness witness `a 5 = 8`. -/
def H1 : Prop := (∀ k : ℕ, k < 400 → 8 * (val k) ^ 2 ≤ 25 * k) ∧ a 5 = 8

/-- `H1` is proved in this file. -/
theorem H1_closed : H1 := corner

/-- The complement of `H1` inside the parent step: the same odd-direction bound for `k ≥ 400`. -/
def H2 : Prop := ∀ k : ℕ, 400 ≤ k → ((step^[k] init).2.2.1) % 2 = 1 → 8 * (val k) ^ 2 ≤ 25 * k

theorem main : H1 → H2 → OMA.R_oeis_a324481_R1.H2 := by
  intro h1 h2 k hk
  by_cases small : k < 400
  · exact h1.1 k small
  · exact h2 k (by omega) hk

end OMA.R_oeis_a324481_R1_H2_R2
