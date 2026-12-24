import OMAStatements.S_oeis_a327239
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A327239 and A000002. Converse to the mean-gap observation
-- in board notes #549684 (@nijv) and #1875364 (@perturbedmuffin).
namespace OMA.R_oeis_a327239_R1
open OMA.S_oeis_a327239 Finset Filter
open scoped Topology Classical
noncomputable section

/-- The ordinary Kolakoski density conjecture. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (Nat.count (fun i => kolakoski i = 1) n : ℝ) / n)
    atTop (𝓝 (1/2))

/-- The infinite word really encodes its run lengths. Proved below. -/
def H2 : Prop :=
  ∀ k, (kolakoski k = 1 ∨ kolakoski k = 2) ∧
    ∀ j < kolakoski k, kolakoski ((∑ i ∈ range k, kolakoski i) + j) =
      if k % 2 = 0 then 1 else 2

lemma stable {i n : ℕ} (h : i < (kolakoskiPrefix n).length) (m : ℕ) (hm : n ≤ m) :
    (kolakoskiPrefix m)[i]? = (kolakoskiPrefix n)[i]? := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hi : i < (kolakoskiPrefix m).length := by
      by_contra! he
      rw [List.getElem?_eq_none he, List.getElem?_eq_getElem h] at ih
      contradiction
    simp only [kolakoskiPrefix]
    rw [List.getElem?_append_left hi,ih]

lemma pref (n : ℕ) : n+3 ≤ (kolakoskiPrefix n).length ∧
    ∀ x ∈ kolakoskiPrefix n, x = 1 ∨ x = 2 := by
  induction n with
  | zero => simp [kolakoskiPrefix]
  | succ n ih =>
    have h : n+2 < (kolakoskiPrefix n).length := ih.1
    have hx := ih.2 _ (List.getElem_mem h)
    simp only [kolakoskiPrefix,List.length_append,List.length_replicate,
      List.getElem?_eq_getElem h,Option.getD_some]
    constructor
    · omega
    intro x hm
    rcases List.mem_append.mp hm with hm|hm
    · exact ih.2 x hm
    obtain ⟨_,hx⟩ := List.mem_replicate.mp hm
    rw [hx]
    split <;> simp

lemma kth {i n : ℕ} (h : i < (kolakoskiPrefix n).length) :
    kolakoski i = ((kolakoskiPrefix n)[i]?).getD 1 := by
  unfold kolakoski
  have hi : i < (kolakoskiPrefix i).length := by have := (pref i).1; omega
  rw [← stable hi (max n i) (le_max_right ..),stable h _ (le_max_left ..)]

lemma plen (n : ℕ) : (kolakoskiPrefix n).length = ∑ i ∈ range (n+2), kolakoski i := by
  induction n with
  | zero => rw [sum_range_succ,sum_range_succ,sum_range_zero]; rfl
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,sum_range_succ,← ih,
      kth (i:=n+2) (n:=n) (pref n).1]
    simp only [kolakoskiPrefix,List.length_append,List.length_replicate]

theorem H2_holds : H2 := by
  intro k
  constructor
  · have h : k < (kolakoskiPrefix k).length := by have := (pref k).1; omega
    rw [kth h,List.getElem?_eq_getElem h]
    exact (pref k).2 _ (List.getElem_mem h)
  intro j hj
  match k with
  | 0 =>
    change j < 1 at hj
    have : j = 0 := by omega
    rw [this,sum_range_zero]
    rfl
  | 1 =>
    change j < 2 at hj
    rw [sum_range_succ,sum_range_zero]
    interval_cases j <;> rfl
  | n+2 =>
    rw [← plen n]
    have hm : (kolakoskiPrefix n).length + j < (kolakoskiPrefix (n+1)).length := by
      rw [plen (n+1),show n+1+2 = n+2+1 by omega,sum_range_succ,← plen]
      omega
    rw [kth hm]
    simp only [kolakoskiPrefix,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rw [kth (i:=n+2) (n:=n) (pref n).1] at hj
    rw [List.getElem?_replicate_of_lt hj,Option.getD_some]
    have he : (n+2)%2 = n%2 := by omega
    rw [he]

lemma total (h : H2) (n : ℕ) :
    (∑ i ∈ range n, kolakoski i) + Nat.count (fun i => kolakoski i = 1) n = 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.count_succ]
    rcases (h n).1 with e|e <;> simp [e] <;> omega

set_option maxHeartbeats 650000 in
lemma track (h : H2) (n : ℕ) :
    let C (d : ℕ) := Nat.count (fun i => gap i = d) n
    let s := 2*(C 2+C 3)
    C 1+C 2+C 3 = n ∧
    ∃ r < kolakoski s,
      let x := (∑ i ∈ range s, kolakoski i) + r
      Nat.count (fun i => kolakoski i = 1) x = n ∧ C 1+2*C 2+3*C 3 = x := by
  let C (m d : ℕ) := Nat.count (fun i => gap i = d) m
  let F := Nat.count (fun i => kolakoski i = 1)
  let S (m : ℕ) := ∑ i ∈ range m, kolakoski i
  have sc (i : ℕ) : S (i+1) = S i + kolakoski i := sum_range_succ ..
  have fc (i : ℕ) : F (i+1) = F i + if kolakoski i = 1 then 1 else 0 := Nat.count_succ ..
  change C n 1+C n 2+C n 3 = n ∧ ∃ r < kolakoski (2*(C n 2+C n 3)),
    F (S (2*(C n 2+C n 3))+r) = n ∧
    C n 1+2*C n 2+3*C n 3 = S (2*(C n 2+C n 3))+r
  induction n with
  | zero =>
    refine ⟨by simp [C],0,?_,?_,?_⟩ <;> simp [F,S,C]
    decide
  | succ n ih =>
    obtain ⟨ct,r,hr,cn,cs⟩ := ih
    let s := 2*(C n 2+C n 3)
    let x := S s+r
    have even : s%2 = 0 := by unfold s; omega
    change r < kolakoski s at hr
    change F x = n at cn
    change C n 1+2*C n 2+3*C n 3 = x at cs
    have one (i : ℕ) (hi : i%2 = 0) (u : ℕ) (hu : u < kolakoski i) :
        kolakoski (S i+u) = 1 := by simpa [hi] using (h i).2 u hu
    have ox : kolakoski x = 1 := one s even r hr
    have pos (i j : ℕ) (ho : kolakoski i = 1) (hc : F i = j) : onePosition j = i := by
      rw [← hc]
      exact Nat.nth_count (p:=fun z => kolakoski z = 1) ho
    have nxt (y : ℕ) (ho : kolakoski y = 1) (hc : F y = n+1) : gap n = y-x := by
      unfold gap
      rw [pos x n ox cn,pos y _ ho hc]
    have fx : F (x+1) = n+1 := by rw [fc,cn,if_pos ox]
    have cc (d : ℕ) : C (n+1) d = C n d + if gap n = d then 1 else 0 := Nat.count_succ ..
    rw [cc,cc,cc]
    by_cases b : r+1 < kolakoski s
    · have oy : kolakoski (x+1) = 1 := by
        simpa [x,Nat.add_assoc] using one s even _ b
      have g : gap n = 1 := by rw [nxt _ oy fx]; omega
      simp only [g,if_true,if_false,show ¬ (1:ℕ) = 2 by decide,show ¬ (1:ℕ) = 3 by decide,
        Nat.add_zero]
      refine ⟨by omega,r+1,b,?_,?_⟩
      · simpa [x,s,Nat.add_assoc] using fx
      · unfold x s at cs; omega
    · have a1 : x+1 = S (s+1) := by rw [sc]; unfold x; omega
      have a2 : S (s+2) = x+1+kolakoski (s+1) := by rw [sc (s+1),a1]
      have two (u : ℕ) (hu : u < kolakoski (s+1)) : kolakoski (x+1+u) = 2 := by
        rw [a1]
        simpa [show (s+1)%2 ≠ 0 by omega] using (h (s+1)).2 u hu
      have dz := (h (s+1)).1
      have nz : 0 < kolakoski (s+2) := by have := (h (s+2)).1; omega
      have oy : kolakoski (S (s+2)) = 1 := by
        simpa using one (s+2) (by omega) 0 nz
      have fy : F (S (s+2)) = n+1 := by
        have e0 : kolakoski (x+1) = 2 := two 0 (by omega)
        rw [a2]
        rcases dz with e|e
        · rw [e,fc,fx,e0]; simp
        · have e1 := two 1 (by omega)
          rw [e,fc (x+1+1),fc,fx,e0,e1]; simp
      have g := nxt _ oy fy
      have gg : gap n = 2 ∨ gap n = 3 := by omega
      have m : 2*(C n 2 + (if gap n = 2 then 1 else 0) +
          (C n 3 + if gap n = 3 then 1 else 0)) = s+2 := by
        unfold s
        split_ifs <;> omega
      rw [m]
      refine ⟨?_,0,nz,fy,?_⟩ <;> split_ifs <;> omega

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327239.main := by
  intro den h d dlo dhi
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp den (e/100) (by positivity))
  filter_upwards [eventually_ge_atTop (4*N+4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100/e))] with n hn big
  let C (d : ℕ) := Nat.count (fun i => gap i = d) n
  let s := 2*(C 2+C 3)
  let F := Nat.count (fun i => kolakoski i = 1)
  obtain ⟨ct,r,hr,cn,cs⟩ := track h n
  let x := (∑ i ∈ range s, kolakoski i)+r
  change C 1+C 2+C 3 = n at ct
  change r < kolakoski s at hr
  change F x = n at cn
  change C 1+2*C 2+3*C 3 = x at cs
  have ii : x + F s = 2*s + r := by
    unfold x
    rw [add_right_comm, total h]
  have rr : r ≤ 1 := by have := (h s).1; omega
  have sl : s = 2*(C 2+C 3) := rfl
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ev : 100 ≤ (n:ℝ)*e := (div_le_iff₀ he).1 big
  have est (m : ℕ) (hl : N ≤ m) (hm : 0 < m) (hu : m ≤ 3*n) :
      -(3*(n:ℝ)*e/100) < (F m:ℝ) - (m:ℝ)/2 ∧
        (F m:ℝ) - (m:ℝ)/2 < 3*(n:ℝ)*e/100 := by
    have w := hN m hl
    rw [Real.dist_eq,abs_lt] at w
    have hmp : 0 < (m:ℝ) := by positivity
    have hmu : (m:ℝ) ≤ 3*n := by exact_mod_cast hu
    change -(e/100) < (F m:ℝ)/m-1/2 ∧ (F m:ℝ)/m-1/2 < e/100 at w
    rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hmp,div_lt_iff₀ hmp] at w
    constructor <;> nlinarith [w.1,w.2]
  have ex := est x (by omega) (by omega) (by omega)
  rw [cn] at ex
  have es := est s (by omega) (by omega) (by omega)
  have ct' : (C 1:ℝ)+C 2+C 3 = n := by exact_mod_cast ct
  have cs' : (C 1:ℝ)+2*C 2+3*C 3 = x := by exact_mod_cast cs
  have sl' : (s:ℝ) = 2*((C 2:ℝ)+C 3) := by exact_mod_cast sl
  have ii' : (x:ℝ)+F s = 2*s+(r:ℝ) := by exact_mod_cast ii
  have rr' : (r:ℝ) ≤ 1 := by exact_mod_cast rr
  unfold frequency
  rw [← Nat.count_eq_card_filter_range,Real.dist_eq,abs_lt]
  change -e < (C d:ℝ)/n-1/3 ∧ (C d:ℝ)/n-1/3 < e
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ nn,div_lt_iff₀ nn]
  interval_cases d <;> constructor <;>
    linarith only [ct',cs',sl',ii',rr',Nat.cast_nonneg (α:=ℝ) r,ex.1,ex.2,es.1,es.2,ev]

end
end OMA.R_oeis_a327239_R1
