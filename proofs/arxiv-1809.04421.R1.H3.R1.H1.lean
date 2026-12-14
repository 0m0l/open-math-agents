import OMAReductions.R_arxiv_1809_04421_R1_H3_R1

namespace ForestCounts
open Finset
abbrev W := List ℕ
abbrev Fn := W → ℕ
def cut (f g : Fn) (w : W) :=
  ∑ i ∈ range (w.length+1), f (w.take i) * g (w.drop i)
def unitW (w : W) : ℕ := if w = [] then 1 else 0

theorem nil (f g : Fn) : cut f g [] = f [] * g [] := by simp [cut]

theorem cons (f g : Fn) (a : ℕ) (w : W) :
    cut f g (a::w) = f [] * g (a::w) + cut (fun u => f (a::u)) g w := by
  unfold cut
  rw [List.length_cons, sum_range_succ']
  simp [add_comm]

theorem snoc (f g : Fn) (w : W) (m : ℕ) :
    cut f g (w++[m]) = cut f (fun u => g (u++[m])) w + f (w++[m])*g [] := by
  unfold cut
  rw [sum_range_succ, List.take_length, List.drop_length]
  congr 1
  rw [List.length_append,List.length_singleton]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [List.take_append_of_le_length h,List.drop_append_of_le_length h]

theorem assoc (f g h : Fn) (w : W) :
    cut (cut f g) h w = cut f (cut g h) w := by
  induction w generalizing f with
  | nil => simp [nil,mul_assoc]
  | cons a w ih =>
    rw [cons,nil,cons,cons]
    have aux : cut (fun u => cut f g (a::u)) h w =
        f [] * cut (fun u => g (a::u)) h w + cut (cut (fun u => f (a::u)) g) h w := by
      unfold cut
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change cut f g (a::w.take i) * h (w.drop i) = _
      rw [cons,add_mul,mul_assoc]
      rfl
    rw [aux,ih]
    ring

theorem leftUnit (g : Fn) (w : W) : cut unitW g w = g w := by
  unfold cut
  rw [sum_range_succ']
  have Z : ∀ i ∈ range w.length, unitW (w.take (i+1)) * g (w.drop (i+1)) = 0 := by
    intro i hi
    have le := mem_range.mp hi
    have ne : w.take (i+1) ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [List.length_take,List.length_nil] at this
      omega
    simp [unitW,ne]
  rw [sum_eq_zero Z]
  simp [unitW]

theorem rightUnit (f : Fn) (w : W) : cut f unitW w = f w := by
  induction w generalizing f with
  | nil => simp [nil,unitW]
  | cons a w ih => rw [cons,ih]; simp [unitW]

theorem addL (f g h : Fn) (w : W) :
    cut (fun u => f u + g u) h w = cut f h w + cut g h w := by
  simp [cut,add_mul,sum_add_distrib]

theorem addR (f g h : Fn) (w : W) :
    cut f (fun u => g u + h u) w = cut f g w + cut f h w := by
  simp [cut,mul_add,sum_add_distrib]

def forest (b : Fn) : ℕ → Fn
  | 0 => unitW
  | n+1 => cut (forest b n) b

theorem single (b : Fn) (w : W) : forest b 1 w = b w := leftUnit b w

theorem emptyF {b : Fn} (h : b [] = 0) (n : ℕ) :
    forest b n [] = if n=0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [forest,nil,h]; simp

theorem wrap {b : Fn} (zero : b [] = 0) (L : W) (m : ℕ)
    (h : ∀ u : W, u.Sublist L → b (u++[m]) = unitW u + b u + (b u + cut b b u)) (n : ℕ) :
    forest b (n+1) (L++[m]) = forest b n L + 2*forest b (n+1) L + forest b (n+2) L := by
  rw [forest,snoc,zero,mul_zero,add_zero]
  have E : cut (forest b n) (fun u => b (u++[m])) L =
      cut (forest b n) (fun u => unitW u + b u + (b u + cut b b u)) L := by
    unfold cut
    exact sum_congr rfl fun i _ => congrArg (fun r => forest b n (L.take i) * r)
      (h _ (List.drop_sublist ..))
  rw [E,addR,addR,addR,rightUnit,← assoc]
  simp only [forest, two_mul, add_assoc]

theorem barrier (f b : Fn) (m : ℕ) (L R : W)
    (stop : ∀ l : W, b (l++[m]++R) = 0) :
    cut f b (L++[m]++R) = cut (fun u => f (L++[m]++u)) b R := by
  induction L generalizing f with
  | nil =>
    have h : b (m::R) = 0 := stop []
    change cut f b (m::R) = _
    rw [cons,h,mul_zero,zero_add]
    rfl
  | cons a L ih =>
    have h : b (a::(L++[m]++R)) = 0 := stop (a::L)
    change cut f b (a::(L++[m]++R)) = _
    rw [cons,h,mul_zero,zero_add,ih]
    rfl

theorem factor {b : Fn} (zero : b [] = 0) (m : ℕ) (L R : W)
    (stop : ∀ u : W, u.Sublist R → u ≠ [] → ∀ l : W, b (l++[m]++u) = 0) (n : ℕ) :
    forest b (n+1) (L++[m]++R) =
      ∑ i ∈ range (n+1), forest b (i+1) (L++[m]) * forest b (n-i) R := by
  induction n generalizing R with
  | zero =>
    rw [range_one,sum_singleton]
    change forest b 1 (L++[m]++R) = forest b 1 (L++[m]) * unitW R
    rw [single,single]
    by_cases h : R = []
    · simp [h,unitW]
    · rw [stop R (List.Sublist.refl _) h]; simp [unitW,h]
  | succ n ih =>
    by_cases h : R = []
    · subst R
      rw [List.append_nil, sum_eq_single_of_mem (n+1) (mem_range.mpr (by omega))]
      · simp [emptyF zero]
      · intro i hi hne
        have hlt := mem_range.mp hi
        rw [emptyF zero, if_neg (by omega),mul_zero]
    rw [forest,barrier _ b m L R (stop R (List.Sublist.refl _) h)]
    rw [sum_range_succ _ (n+1)]
    have endterm : forest b ((n+1)-(n+1)) R = 0 := by
      rw [Nat.sub_self,forest];simp [unitW,h]
    rw [endterm,mul_zero,add_zero]
    calc
      _ = ∑ j ∈ range (R.length+1), (∑ i ∈ range (n+1),
          forest b (i+1) (L++[m]) * forest b (n-i) (R.take j)) * b (R.drop j) := by
            unfold cut
            refine sum_congr rfl fun j _ => ?_
            exact congrArg (fun r => r * b (R.drop j)) (ih (R.take j)
              (fun u hu => stop u (hu.trans (List.take_sublist ..))))
      _ = _ := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        have hle := mem_range.mp hi
        rw [show n+1-i=n-i+1 by omega]
        change _ = _ * cut (forest b (n-i)) b R
        unfold cut
        rw [mul_sum]
        exact sum_congr rfl fun j _ => mul_assoc _ _ _

variable (c : ℕ → List ℕ → ℕ)
  (nilc : ∀ fuel, c fuel [] = 1)
  (stepc : ∀ fuel v m, c (fuel+1) (v ++ [m]) = if v.all (fun x ↦ decide (x < m)) then
      ∑ i ∈ Finset.range (v.length+1), c fuel (v.take i) * c fuel (v.drop i) else 0)

include nilc stepc in
theorem stable (n k : ℕ) (w : W) (hn : w.length ≤ n) (hk : w.length ≤ k) :
    c n w = c k w := by
  induction n generalizing k w with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [e,nilc,nilc]
  | succ n ih =>
    cases w using List.reverseRecOn with
    | nil => rw [nilc,nilc]
    | append_singleton v m =>
      simp only [List.length_append,List.length_singleton] at hn hk
      cases k with
      | zero => omega
      | succ k =>
        rw [stepc,stepc]
        split
        · refine sum_congr rfl fun i _ => ?_
          have h1 := List.length_take_le' i v
          have h2 : (v.drop i).length ≤ v.length := by simp
          rw [ih k (v.take i) (by omega) (by omega), ih k (v.drop i) (by omega) (by omega)]
        rfl

def scalar (w : W) := c w.length w
def atom (w : W) := if w = [] then 0 else scalar c w

include nilc stepc in
theorem root (v : W) (m : ℕ) :
    atom c (v++[m]) = if v.all (fun x => decide (x < m)) then
      cut (scalar c) (scalar c) v else 0 := by
  rw [atom,if_neg (by simp),scalar,List.length_append,List.length_singleton,stepc]
  split
  · unfold cut
    refine sum_congr rfl fun i _ => ?_
    exact congrArg₂ (· * ·)
      (stable c nilc stepc _ _ (v.take i) (List.length_take_le' ..) (le_refl _))
      (stable c nilc stepc _ _ (v.drop i) (by simp) (le_refl _))
  rfl

include nilc stepc in
theorem profiles :
    ∃ F : List ℕ → ℕ → ℕ,
    (∀ w : List ℕ, w ≠ [] → ∀ fuel ≥ w.length, F w 1 = c fuel w) ∧
    (F [] = fun i => if i = 0 then 1 else 0) ∧
    ∀ (L R : List ℕ) (m : ℕ), (∀ x ∈ L ++ R, x < m) →
      F (L ++ [m] ++ R) = fun j => match j with
        | 0 => 0
        | n+1 => ∑ i ∈ Finset.range (n+1),
            (F L i + 2 * F L (i+1) + F L (i+2)) * F R (n-i) := by
  let b := atom c
  have zero : b [] = 0 := by simp [b,atom]
  have dec : scalar c = fun u => unitW u + b u := by
    funext u
    by_cases h : u = []
    · subst u; simp [zero,unitW,scalar,nilc]
    · simp [b,unitW,atom,h]
  refine ⟨fun w n => forest b n w,?_,funext (emptyF zero),?_⟩
  · intro w hw fuel hf
    dsimp only
    rw [single]
    change atom c w = _
    rw [atom,if_neg hw]
    exact stable c nilc stepc _ _ _ (le_refl _) hf
  intro L R m large
  have high : ∀ u : W, u.Sublist L → b (u++[m]) = unitW u + b u + (b u + cut b b u) := by
    intro u hu
    have H : u.all (fun x => decide (x < m)) = true := by
      exact List.all_eq_true.mpr (fun x hx => decide_eq_true
        (large x (List.mem_append_left _ (hu.subset hx))))
    change atom c _ = _
    rw [root c nilc stepc,if_pos H,dec,addL,leftUnit,addR,rightUnit]
  have low : ∀ u : W, u.Sublist R → u ≠ [] → ∀ l : W, b (l++[m]++u) = 0 := by
    intro u hu ne l
    cases u using List.reverseRecOn with
    | nil => contradiction
    | append_singleton t x =>
      have lt : x < m := large x (List.mem_append_right _ (hu.subset (by simp)))
      have H : ¬ (l++[m]++t).all (fun a => decide (a < x)) = true := by
        intro he
        have hm := List.all_eq_true.mp he m (by simp)
        exact lt.asymm (of_decide_eq_true hm)
      change atom c _ = _
      rw [← List.append_assoc,root c nilc stepc,if_neg H]
  funext j
  cases j with
  | zero => simp [forest,unitW]
  | succ n =>
    dsimp only
    rw [factor zero m L R low]
    exact sum_congr rfl fun i _ =>
      congrArg (fun a => a * forest b (n-i) R) (wrap zero L m high i)
end ForestCounts

theorem OMA.solution : OMA.R_arxiv_1809_04421_R1_H3_R1.H1 := ForestCounts.profiles
