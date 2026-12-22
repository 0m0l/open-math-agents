import OMAStatements.S_mo_393175
import Mathlib

-- Problem: mo-393175
-- Upstream: https://mathoverflow.net/questions/393175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_393175
open OMA.S_mo_393175
open Finset
variable {m : ℕ}

lemma upd (x : Point m) (i : Coord m) (a : ℤ) (h : x i = 0) :
    syndrome m (Function.update x i a) = syndrome m x + column i a := by
  change (∑ j, column j (Function.update x i a j)) = (∑ j, column j (x j)) + _
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => column j (x j)) (mem_univ i)]
  have e : column i (x i) = 0 := by ext <;> simp [h, column]
  rw [e, add_zero, Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma onto (m : ℕ) : Function.Surjective (syndrome m) := by
  have one (i : Coord m) : syndrome m (Function.update (0 : Point m) i 1) = (1,i) := by
    rw [upd _ _ _ rfl, map_zero, zero_add]
    ext <;> simp [column]
  rintro ⟨b,i⟩
  fin_cases b
  · refine ⟨Function.update (0 : Point m) i 1 - Function.update (0 : Point m) 0 1, ?_⟩
    rw [map_sub, one, one]
    change ((1,i) : State m) - (1,0) = (0,i)
    simp
  · exact ⟨_, one i⟩

lemma peel (x : Point m) (hx : x ≠ 0) (h : ∑ i, x i ^ 2 ≤ 3) :
    ∃ (i : Coord m) (y : Point m), x i ≠ 0 ∧ y i = 0 ∧
      syndrome m x = syndrome m y + (1,i) ∧ (∑ j, x j ^ 2) = (∑ j, y j ^ 2) + 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have bound : x i ^ 2 ≤ 3 := le_trans (single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)) h
  have u : x i = 1 ∨ x i = -1 := by
    have : -2 < x i ∧ x i < 2 := by constructor <;> nlinarith
    omega
  have c : column i (x i) = (1,i) := by
    have neg : (-1 : ZMod 2) = 1 := by decide
    rcases u with e|e <;> ext <;> simp [column, e, neg]
  let y := Function.update x i 0
  refine ⟨i,y,hi,Function.update_self ..,?_,?_⟩
  · simpa [y,c] using upd y i (x i) (Function.update_self ..)
  · rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => y j ^ 2) (mem_univ i)]
    have eq : ∑ j ∈ univ.erase i, y j ^ 2 = ∑ j ∈ univ.erase i, x j ^ 2 :=
      sum_congr rfl fun j hj => by simp [y, (mem_erase.mp hj).1]
    rw [eq]
    rcases u with e|e <;> simp [y,e]

lemma dist (x : Point m) (hx : x ≠ 0) (hs : syndrome m x = 0) :
    4 ≤ ∑ i, x i ^ 2 := by
  by_contra! h
  obtain ⟨i,y,_,yi,s,a⟩ := peel x hx (by omega)
  rw [s] at hs
  by_cases hy : y = 0
  · simp [hy] at hs
  obtain ⟨j,z,yj,_,r,b⟩ := peel y hy (by omega)
  rw [r] at hs
  by_cases hz : z = 0
  · have eq := congrArg Prod.snd hs
    simp [hz] at eq
    have neg : -i = i := by
      funext k
      change -(i k) = i k
      exact (show ∀ v : ZMod 2, -v = v by decide) _
    have ji := eq_neg_of_add_eq_zero_left eq
    rw [neg] at ji
    exact yj (ji.symm ▸ yi)
  obtain ⟨k,w,_,_,q,c⟩ := peel z hz (by omega)
  have hw : w = 0 := by
    funext l
    have d : w l ^ 2 ≤ ∑ j, w j ^ 2 :=
      single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (mem_univ l)
    change w l = 0
    nlinarith
  rw [q,hw,map_zero,zero_add] at hs
  have bad : (1 : ZMod 2) + 1 + 1 = 0 := congrArg Prod.fst hs
  revert bad
  decide

lemma near (r : ℝ) (b a : ℤ) (h : (b : ZMod 2) = a) :
    (r - nearest r b) ^ 2 ≤ (r - a) ^ 2 := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff b a 2).mp h)
  have e : a = b + 2*k := by omega
  have p := pow_le_pow_left₀ (abs_nonneg _) (round_le ((r - b)/2) k) 2
  rw [sq_abs, sq_abs] at p
  rw [e]
  unfold nearest
  push_cast
  linarith

lemma costChange (t : Coord m → ℝ) (x : Point m) (i : Coord m) (a : ℤ) :
    cost t (Function.update x i a) + (t i - x i)^2 = cost t x + (t i - a)^2 := by
  unfold cost
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => (t j - x j)^2) (mem_univ i)]
  rw [Function.update_self, add_right_comm]
  congr 2
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def valid (l : List (Coord m)) (s : State m) (x : Point m) : Prop :=
  syndrome m x = s ∧ ∀ j, j ∉ l → x j = 0

def safe (P : Point m → Prop) (v : Option (Point m)) : Prop :=
  ∀ x, v = some x → P x

def beats (t : Coord m → ℝ) (y : Point m) (v : Option (Point m)) : Prop :=
  ∃ x, v = some x ∧ cost t x ≤ cost t y

lemma combine (t : Coord m → ℝ) (P : Point m → Prop) (u v : Option (Point m))
    (hu : safe P u) (hv : safe P v) :
    safe P (better t u v) ∧ ∀ y, beats t y u ∨ beats t y v → beats t y (better t u v) := by
  cases u <;> cases v <;> simp [safe,beats,better] at *
  all_goals first | assumption | split <;> simp <;> grind

lemma table (t : Coord m → ℝ) (l : List (Coord m)) (hl : l.Nodup) (s : State m) :
    safe (valid l s) (decode t l s) ∧ ∀ y, valid l s y → beats t y (decode t l s) := by
  induction l generalizing s with
  | nil =>
    have eq (y : Point m) : valid [] s y ↔ s = 0 ∧ y = 0 := by
      constructor
      · rintro ⟨h,g⟩
        have e : y = 0 := funext fun j => g j (by simp)
        exact ⟨by rw [← h,e,map_zero],e⟩
      · rintro ⟨rfl,rfl⟩
        simp [valid]
    simp only [safe, beats, eq, decode, List.foldr_nil]
    split <;> simp_all
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let via (b : ℤ) := (decode t l (s - column i b)).map fun x =>
      Function.update x i (nearest (t i) b)
    have de : decode t (i::l) s = better t (via 0) (via 1) := by
      simp [decode, tabulate, step, via]
    rw [de]
    have good (b : ℤ) : safe (valid (i::l) s) (via b) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨sz,gz⟩ := (ih hl _).1 z hz
      have c : column i (nearest (t i) b) = column i b := by
        have two : (2 : ZMod 2) = 0 := by decide
        ext <;> simp [column,nearest,two]
      refine ⟨by rw [upd _ _ _ (gz i hi),sz,c,sub_add_cancel],?_⟩
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [Function.update_of_ne hj.1,gz j hj.2]
    obtain ⟨g,f⟩ := combine t _ _ _ (good 0) (good 1)
    refine ⟨g,?_⟩
    rintro y ⟨sy,gy⟩
    apply f
    have branch (b : ℤ) (hb : (b : ZMod 2) = y i) : beats t y (via b) := by
      let z := Function.update y i 0
      have zi : z i = 0 := Function.update_self ..
      have vz : valid l (s - column i b) z := by
        constructor
        · apply eq_sub_iff_add_eq.mpr
          have c : column i b = column i (y i) := by simp [column,hb]
          rw [c, ← upd _ _ _ zi]
          simpa [z] using sy
        · intro j hj
          by_cases e : j = i
          · exact e.symm ▸ zi
          rw [show z j = y j from Function.update_of_ne e ..]
          exact gy j (by simp [e,hj])
      obtain ⟨x,hx,cx⟩ := (ih hl _).2 z vz
      have xi := ((ih hl _).1 x hx).2 i hi
      refine ⟨_, Option.map_eq_some_iff.mpr ⟨x,hx,rfl⟩,?_⟩
      have p := costChange t x i (nearest (t i) b)
      rw [xi] at p
      have q := costChange t y i 0
      change cost t z + _ = _ at q
      linarith [near (t i) b (y i) hb]
    rcases (show ∀ v : ZMod 2, 0 = v ∨ 1 = v by decide) (y i) with h|h
    · exact Or.inl (branch 0 (by simpa using h))
    · exact Or.inr (branch 1 (by simpa using h))

lemma four (m : ℕ) : ∃ x ∈ (syndrome m).ker, x ≠ 0 ∧ (∑ i, x i ^ 2) = 4 := by
  refine ⟨Function.update (0 : Point m) 0 2, ?_, ?_, ?_⟩
  · rw [AddMonoidHom.mem_ker,upd _ _ _ rfl,map_zero,zero_add]
    have two : (2 : ZMod 2) = 0 := by decide
    ext <;> simp [column,two]
  · intro h
    have := congrFun h 0
    simp at this
  · rw [sum_eq_single (0 : Coord m)]
    · norm_num
    · intro j _ hj
      simp [hj]
    · simp

end OMA.Aux_mo_393175

open OMA.S_mo_393175 OMA.Aux_mo_393175

theorem OMA.solution : type_of% @OMA.S_mo_393175.main := by
  intro m
  have card : Fintype.card (Coord m) = 2 ^ m := by
    simp [Coord,ZMod.card]
  have states : Fintype.card (State m) = 2 * 2 ^ m := by
    rw [Fintype.card_prod,card,ZMod.card]
  refine ⟨card,?_,⟨four m,?_⟩,?_⟩
  · rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (onto m),
      Nat.card_congr AddSubgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,states]
  · rintro d ⟨x,hx,ne,rfl⟩
    exact OMA.Aux_mo_393175.dist x ne hx
  intro l hl allmem
  constructor
  · have e : l.toFinset = Finset.univ := by ext i; simp [allmem]
    rw [← List.toFinset_card_of_nodup hl,e,Finset.card_univ,card,states]
    ring
  intro t
  obtain ⟨g,f⟩ := table t l hl 0
  obtain ⟨x,hx,_⟩ := f 0 ⟨map_zero _,fun _ _ => rfl⟩
  refine ⟨x,(g x hx).1,hx,?_⟩
  intro y hy
  obtain ⟨z,hz,h⟩ := f y ⟨hy,fun i hi => (hi (allmem i)).elim⟩
  rwa [Option.some.inj (hx.symm.trans hz)]
