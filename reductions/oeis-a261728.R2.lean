import OMAStatements.S_oeis_a261728
import Mathlib

/-!
# The greedy permutation A261728 and two Collatz obstructions

We prove Shevelev's formula for every term of the greedy recurrence by
characterizing membership in each finite prefix. The displayed inverse gives
the permutation unconditionally. This leaves two dynamical questions.
Four residue classes modulo 32 suffice for the minima of nontrivial cycles.
For arbitrarily late bounded returns we may also discard seeds equal to 2 modulo 3.

Source for the closed form: V. Shevelev, https://oeis.org/A261728 (2015).
Credit: @sknowledge1
-/

namespace OMA.R_oeis_a261728_R2

open OMA.S_oeis_a261728

private def value (i : ℕ) : ℕ :=
  if i % 2 = 0 then 3 * (i / 2) else if i % 6 = 1 then i
  else if i % 6 = 3 then i + 1 else i / 2

private def seen (n m : ℕ) : Prop :=
  0 < m ∧ ((m % 3 = 0 ∧ 2*m ≤ 3*n) ∨ (m % 6 = 1 ∧ m ≤ n) ∨
    (m % 6 = 4 ∧ m ≤ n+1) ∨ (m % 3 = 2 ∧ 2*m+1 ≤ n))

private def offered (n m : ℕ) : Prop :=
  (∃ k, seen n k ∧ m = 3*k+1) ∨ seen n (2*m)

private theorem step_seen (n m : ℕ) :
    seen (n+1) m ↔ m = value (n+1) ∨ seen n m := by
  unfold seen value
  split_ifs <;> omega

private theorem fresh (n : ℕ) : ¬seen n (value (n+1)) := by
  unfold value seen
  split_ifs <;> omega

private theorem offered_value (n : ℕ) (hn : 0 < n) (ho : (n+1)%2 ≠ 0) :
    offered n (value (n+1)) := by
  unfold offered value
  simp only [if_neg ho]
  split_ifs with h1 h3
  · left
    refine ⟨n/3, ?_, by omega⟩
    unfold seen
    omega
  · left
    refine ⟨(n+1)/3, ?_, by omega⟩
    unfold seen
    omega
  · right
    unfold seen
    omega

private theorem minimal_value {n m : ℕ} (ho : (n+1)%2 ≠ 0)
    (hf : ¬seen n m) (hc : offered n m) : value (n+1) ≤ m := by
  unfold offered at hc
  unfold seen at hf hc
  rcases hc with ⟨k,hk,rfl⟩ | hk <;> unfold value <;> split_ifs <;> omega

private theorem candidate_spec (l : List ℕ) (m : ℕ) :
    m ∈ candidates l ↔ (∃ k ∈ l, m = 3*k+1) ∨ 2*m ∈ l := by
  simp only [candidates, List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,hm⟩
    split_ifs at hm with he
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with h | h
      · exact Or.inl ⟨k,hk,h⟩
      · exact Or.inr ((show 2*m = k by omega).symm ▸ hk)
    · exact Or.inl ⟨k,hk,by simpa using hm⟩
  · rintro (⟨k,hk,rfl⟩ | h)
    · exact ⟨k,hk,by split_ifs <;> simp⟩
    · exact ⟨2*m,h,by simp⟩

private theorem prefix_step {n : ℕ} (hist : ∀ m, m ∈ reversedPrefix n ↔ seen n m) :
    reversedPrefix (n+1) = value (n+1) :: reversedPrefix n := by
  by_cases hn : n = 0
  · subst n
    rfl
  by_cases he : (n+1)%2 = 0
  · simp [reversedPrefix,hn,he,value]
  let good := (candidates (reversedPrefix n)).filter fun k => !(reversedPrefix n).contains k
  have good_spec (m : ℕ) : m ∈ good ↔ offered n m ∧ ¬seen n m := by
    simp [good,candidate_spec,hist,offered]
  have least : good.min? = some (value (n+1)) :=
    List.min?_eq_some_iff.mpr ⟨(good_spec _).mpr ⟨offered_value n (by omega) he,fresh n⟩,
      fun m hm => minimal_value he ((good_spec m).mp hm).2 ((good_spec m).mp hm).1⟩
  simp only [reversedPrefix,if_neg hn,if_neg he]
  change good.min?.getD 0 :: reversedPrefix n = _
  rw [least]
  rfl

theorem prefix_spec (n m : ℕ) : m ∈ reversedPrefix n ↔ seen n m := by
  induction n generalizing m with
  | zero => simp [reversedPrefix,seen]; omega
  | succ n ih => rw [prefix_step ih,List.mem_cons,ih,step_seen]

theorem exact_value (n : ℕ) : term n = value n := by
  cases n with
  | zero => rfl
  | succ n => simp only [term,prefix_step (prefix_spec n),List.headD_cons]

/-- Shevelev's formulas for positive indices, with the even formula also valid at zero. -/
theorem shevelev_formulas :
    (∀ k : ℕ, term (2*k) = 3*k) ∧ (∀ k : ℕ, term (6*k+1) = 6*k+1) ∧
    (∀ k : ℕ, term (6*k+3) = 6*k+4) ∧ (∀ k : ℕ, term (6*k+5) = 3*k+2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro k <;> rw [exact_value] <;> unfold value <;> split_ifs <;> omega

private def position (m : ℕ) : ℕ :=
  if m % 3 = 0 then 2*(m/3) else if m % 3 = 2 then 2*m+1
  else if m % 6 = 1 then m else m-1

theorem value_position (m : ℕ) : value (position m) = m := by
  unfold value position
  split_ifs <;> omega

theorem position_value (i : ℕ) : position (value i) = i := by
  unfold value position
  split_ifs <;> omega

theorem permutes : Set.BijOn term (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change 0 < i at hi
    change 0 < term i
    rw [exact_value]
    unfold value
    split_ifs <;> omega
  · intro i _ j _ hij
    rw [exact_value,exact_value] at hij
    simpa only [position_value] using congrArg position hij
  · intro m hm
    change 0 < m at hm
    refine ⟨position m,?_,(exact_value _).trans (value_position m)⟩
    change 0 < position m
    unfold position
    split_ifs <;> omega

open Function

private def hardResidue (n : ℕ) : Prop := n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31

private theorem iter_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < collatzStep^[k] n := by
  have pos (x : ℕ) (hx : 0 < x) : 0 < collatzStep x := by unfold collatzStep; split <;> omega
  induction k with
  | zero => exact hn
  | succ k ih => rw [iterate_succ_apply']; exact pos _ ih

private theorem drop2 (t : ℕ) : collatzStep^[1] (2*t+0) = 1*t+0 := by
  change collatzStep (2*t+0) = _
  have h0 : collatzStep (2*t+0) = 1*t+0 := by unfold collatzStep; split <;> omega
  rw [h0]

private theorem drop4 (t : ℕ) : collatzStep^[3] (4*t+1) = 3*t+1 := by
  change collatzStep (collatzStep (collatzStep (4*t+1))) = _
  have h0 : collatzStep (4*t+1) = 12*t+4 := by unfold collatzStep; split <;> omega
  rw [h0]
  have h1 : collatzStep (12*t+4) = 6*t+2 := by unfold collatzStep; split <;> omega
  rw [h1]
  have h2 : collatzStep (6*t+2) = 3*t+1 := by unfold collatzStep; split <;> omega
  rw [h2]

private theorem drop16 (t : ℕ) : collatzStep^[6] (16*t+3) = 9*t+2 := by
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (16*t+3)))))) = _
  have h0 : collatzStep (16*t+3) = 48*t+10 := by unfold collatzStep; split <;> omega
  rw [h0]
  have h1 : collatzStep (48*t+10) = 24*t+5 := by unfold collatzStep; split <;> omega
  rw [h1]
  have h2 : collatzStep (24*t+5) = 72*t+16 := by unfold collatzStep; split <;> omega
  rw [h2]
  have h3 : collatzStep (72*t+16) = 36*t+8 := by unfold collatzStep; split <;> omega
  rw [h3]
  have h4 : collatzStep (36*t+8) = 18*t+4 := by unfold collatzStep; split <;> omega
  rw [h4]
  have h5 : collatzStep (18*t+4) = 9*t+2 := by unfold collatzStep; split <;> omega
  rw [h5]

private theorem drop32 (t : ℕ) : collatzStep^[8] (32*t+11) = 27*t+10 := by
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32*t+11)))))))) = _
  have h0 : collatzStep (32*t+11) = 96*t+34 := by unfold collatzStep; split <;> omega
  rw [h0]
  have h1 : collatzStep (96*t+34) = 48*t+17 := by unfold collatzStep; split <;> omega
  rw [h1]
  have h2 : collatzStep (48*t+17) = 144*t+52 := by unfold collatzStep; split <;> omega
  rw [h2]
  have h3 : collatzStep (144*t+52) = 72*t+26 := by unfold collatzStep; split <;> omega
  rw [h3]
  have h4 : collatzStep (72*t+26) = 36*t+13 := by unfold collatzStep; split <;> omega
  rw [h4]
  have h5 : collatzStep (36*t+13) = 108*t+40 := by unfold collatzStep; split <;> omega
  rw [h5]
  have h6 : collatzStep (108*t+40) = 54*t+20 := by unfold collatzStep; split <;> omega
  rw [h6]
  have h7 : collatzStep (54*t+20) = 27*t+10 := by unfold collatzStep; split <;> omega
  rw [h7]

private theorem drop23 (t : ℕ) : collatzStep^[8] (32*t+23) = 27*t+20 := by
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (32*t+23)))))))) = _
  have h0 : collatzStep (32*t+23) = 96*t+70 := by unfold collatzStep; split <;> omega
  rw [h0]
  have h1 : collatzStep (96*t+70) = 48*t+35 := by unfold collatzStep; split <;> omega
  rw [h1]
  have h2 : collatzStep (48*t+35) = 144*t+106 := by unfold collatzStep; split <;> omega
  rw [h2]
  have h3 : collatzStep (144*t+106) = 72*t+53 := by unfold collatzStep; split <;> omega
  rw [h3]
  have h4 : collatzStep (72*t+53) = 216*t+160 := by unfold collatzStep; split <;> omega
  rw [h4]
  have h5 : collatzStep (216*t+160) = 108*t+80 := by unfold collatzStep; split <;> omega
  rw [h5]
  have h6 : collatzStep (108*t+80) = 54*t+40 := by unfold collatzStep; split <;> omega
  rw [h6]
  have h7 : collatzStep (54*t+40) = 27*t+20 := by unfold collatzStep; split <;> omega
  rw [h7]

private theorem residue_or_drop (n : ℕ) (hn : 1 < n) :
    hardResidue n ∨ ∃ k, collatzStep^[k] n < n := by
  by_cases h : hardResidue n
  · exact Or.inl h
  right
  unfold hardResidue at h
  by_cases he : n%2 = 0
  · refine ⟨1,?_⟩
    calc collatzStep^[1] n = collatzStep^[1] (2*(n/2)+0) := by congr 1 <;> omega
         _ = _ := drop2 _
         _ < n := by omega
  by_cases h4 : n%4 = 1
  · refine ⟨3,?_⟩
    calc collatzStep^[3] n = collatzStep^[3] (4*(n/4)+1) := by congr 1 <;> omega
         _ = _ := drop4 _
         _ < n := by omega
  by_cases h16 : n%16 = 3
  · refine ⟨6,?_⟩
    calc collatzStep^[6] n = collatzStep^[6] (16*(n/16)+3) := by congr 1 <;> omega
         _ = _ := drop16 _
         _ < n := by omega
  refine ⟨8,?_⟩
  have er : n%2 = (n%32)%2 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32)).symm
  have fr : n%4 = (n%32)%4 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32)).symm
  have sr : n%16 = (n%32)%16 := (Nat.mod_mod_of_dvd n (by decide : 16 ∣ 32)).symm
  have rlt : n%32 < 32 := Nat.mod_lt _ (by decide)
  have table : ∀ r : Fin 32, r.val%2 ≠ 0 → r.val%4 ≠ 1 → r.val%16 ≠ 3 →
      ¬(r.val = 7 ∨ r.val = 15 ∨ r.val = 27 ∨ r.val = 31) → r.val = 11 ∨ r.val = 23 := by decide
  obtain h11 | h23 : n%32 = 11 ∨ n%32 = 23 :=
    table ⟨n%32,rlt⟩ (er ▸ he) (fr ▸ h4) (sr ▸ h16) h
  · calc collatzStep^[8] n = collatzStep^[8] (32*(n/32)+11) := by congr 1 <;> omega
         _ = _ := drop32 _
         _ < n := by omega
  · calc collatzStep^[8] n = collatzStep^[8] (32*(n/32)+23) := by congr 1 <;> omega
         _ = _ := drop23 _
         _ < n := by omega

/-- Among these starting values, some finite initial interval is visited arbitrarily late. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → (n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31) → n%3 ≠ 2 →
  ∃ B : ℕ, ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ collatzStep^[k] n ≤ B

/-- None of the four surviving residue classes contains the minimum of a nontrivial cycle. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → (n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31) → (∀ k : ℕ, n ≤ collatzStep^[k] n) →
  ∀ p : ℕ, 0 < p → collatzStep^[p] n ≠ n

section

private abbrev reaches (n : ℕ) := ∃ k : ℕ, collatzStep^[k] n = 1

private theorem reaches_of_iterate {n k : ℕ} (h : reaches (collatzStep^[k] n)) : reaches n := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+k,by rw [iterate_add_apply,hj]⟩

private theorem reaches_step {n : ℕ} (h : reaches n) : reaches (collatzStep n) := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero =>
    change n = 1 at hj
    subst n
    exact ⟨2,rfl⟩
  | succ j => exact ⟨j,by rwa [iterate_succ_apply] at hj⟩

private theorem recurrence_collision {n B : ℕ}
    (hv : ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ collatzStep^[k] n ≤ B) :
    ∃ i j : ℕ, i < j ∧ collatzStep^[i] n = collatzStep^[j] n := by
  classical
  let f := fun k : ℕ => collatzStep^[k] n
  have hn : ¬ Function.Injective f := by
    intro hi
    have hfin : (f ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage hi.injOn
    obtain ⟨T,hT⟩ := hfin.bddAbove
    obtain ⟨k,hk,hle⟩ := hv (T+1)
    have hbound : k ≤ T := hT (show k ∈ f ⁻¹' Set.Iic B from hle)
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  by_cases h : i<j
  · exact ⟨i,j,h,hij⟩
  · exact ⟨j,i,by omega,hij.symm⟩

private theorem reaches_of_collision (hc : H2) {n i j : ℕ} (hn : 0 < n) (hij : i < j)
    (he : collatzStep^[i] n = collatzStep^[j] n) : reaches n := by
  classical
  let y := collatzStep^[i] n
  have hper : IsPeriodicPt collatzStep (j-i) y := by
    change collatzStep^[j-i] (collatzStep^[i] n) = _
    rw [← iterate_add_apply,show j-i+i = j by omega]
    exact he.symm
  have hex : ∃ q : ℕ, ∃ t : ℕ, collatzStep^[t] y = q := ⟨y,0,rfl⟩
  let q := Nat.find hex
  obtain ⟨t,ht⟩ : ∃ t : ℕ, collatzStep^[t] y = q := Nat.find_spec hex
  have hp : 0 < q := ht ▸ iter_pos t (iter_pos i hn)
  have hm (k : ℕ) : q ≤ collatzStep^[k] q := by
    apply Nat.find_min' hex
    exact ⟨k+t,by rw [iterate_add_apply,ht]⟩
  by_cases h1 : q = 1
  · apply reaches_of_iterate (k:=i)
    exact ⟨t,ht.trans h1⟩
  have hbig : 1 < q := by omega
  rcases residue_or_drop q hbig with hres | ⟨k,hk⟩
  · have period := hper.apply_iterate t
    rw [ht] at period
    exact False.elim (hc q hbig hres hm (j-i) (by omega) period)
  · exact False.elim ((Nat.not_lt_of_ge (hm k)) hk)

theorem collatz_of_conditions (h1 : H1) (h2 : H2) (n : ℕ) : 0 < n → reaches n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases one : n = 1
    · exact ⟨0,one⟩
    have hbig : 1 < n := by omega
    rcases residue_or_drop n hbig with hres | ⟨k,hk⟩
    · by_cases h3 : n%3 = 2
      · let m := 2*(n/3)+1
        have hm : m < n := by dsimp [m]; omega
        have hr := reaches_step (reaches_step (ih m hm (by dsimp [m]; omega)))
        have e1 : collatzStep m = 2*n := by unfold collatzStep m; split <;> omega
        have e2 : collatzStep (2*n) = n := by unfold collatzStep; split <;> omega
        rwa [e1,e2] at hr
      · obtain ⟨B,hB⟩ := h1 n hbig hres h3
        obtain ⟨i,j,hij,e⟩ := recurrence_collision hB
        exact reaches_of_collision h2 hn hij e
    · exact reaches_of_iterate (ih _ hk (iter_pos k hn))

theorem conditions_of_convergence (hc : ∀ n : ℕ, 0 < n → reaches n) : H1 ∧ H2 := by
  constructor
  · intro n hn _ _
    refine ⟨1,fun t => ?_⟩
    obtain ⟨j,hj⟩ := hc _ (iter_pos t (by omega : 0 < n))
    exact ⟨j+t,by omega,by rw [iterate_add_apply,hj]⟩
  · intro n hn _ hm
    obtain ⟨t,ht⟩ := hc n (by omega)
    have := hm t
    omega

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261728.main := by
  intro h1 h2
  exact ⟨fun _ => collatz_of_conditions h1 h2, fun _ => permutes⟩

end OMA.R_oeis_a261728_R2

