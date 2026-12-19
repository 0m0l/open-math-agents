import OMAStatements.S_mo_308107

/-!
# Stirling permutations and Dirichlet eta values

The insertion recurrence identifies the descent numerator of the Stirling diagonal.
An alternating-sum functional on real polynomials evaluates both its binomial basis
and its power basis, the latter via Bernoulli polynomials and Riemann zeta values.
The combinatorial starting point is Gessel and Stanley, Stirling polynomials (1978).
-/

/-! Inserting an adjacent pair of new largest entries is a bijection. -/

open OMA.S_mo_308107
open Finset
namespace StirlingEta

abbrev Word (k : ℕ) := Fin (2*k) → Fin k
abbrev ValidWord (k : ℕ) := {w : Word k // IsStirlingPermutation w}
abbrev Slot (k : ℕ) := Fin (2*k+1)

def oldPos {k : ℕ} (g : Slot k) (t : Fin (2*k)) : Fin (2*(k+1)) :=
  ⟨if t.val < g.val then t.val else t.val+2, by split <;> omega⟩

theorem oldPos_strict {k : ℕ} (g : Slot k) : StrictMono (oldPos g) := by
  intro a b hab
  change a.val < b.val at hab
  change (if a.val < g.val then a.val else a.val+2) <
    (if b.val < g.val then b.val else b.val+2)
  split <;> split <;> omega

def atGap {k : ℕ} (g : Slot k) : Fin (2*(k+1)) := ⟨g.val, by omega⟩
def nextGap {k : ℕ} (g : Slot k) : Fin (2*(k+1)) := ⟨g.val+1, by omega⟩

def insertPair {k : ℕ} (g : Slot k) (w : Word k) : Word (k+1) := fun t =>
  if h : t.val < g.val then (w ⟨t.val, by omega⟩).castSucc
  else if h' : t.val < g.val+2 then Fin.last k
  else (w ⟨t.val-2, by have := t.isLt; omega⟩).castSucc

@[simp] theorem insert_old {k : ℕ} (g : Slot k) (w : Word k) (t : Fin (2*k)) :
    insertPair g w (oldPos g t) = (w t).castSucc := by
  by_cases h : t.val < g.val
  · simp [insertPair, oldPos, h]
  · have h₁ : ¬t.val+2 < g.val := by omega
    have h₂ : ¬t.val+2 < g.val+2 := by omega
    simp [insertPair, oldPos, h, h₁, h₂]

@[simp] theorem insert_gap {k : ℕ} (g : Slot k) (w : Word k) :
    insertPair g w (atGap g) = Fin.last k := by simp [atGap, insertPair]
@[simp] theorem insert_next {k : ℕ} (g : Slot k) (w : Word k) :
    insertPair g w (nextGap g) = Fin.last k := by simp [nextGap, insertPair]

theorem positions {k : ℕ} (g : Slot k) (t : Fin (2*(k+1))) :
    t = atGap g ∨ t = nextGap g ∨ ∃ a, t = oldPos g a := by
  by_cases h : t.val < g.val
  · refine Or.inr (Or.inr ⟨⟨t.val, by omega⟩, Fin.ext ?_⟩)
    simp [oldPos,h]
  by_cases e : t.val = g.val
  · exact Or.inl (Fin.ext e)
  by_cases e' : t.val = g.val+1
  · exact Or.inr (Or.inl (Fin.ext e'))
  refine Or.inr (Or.inr ⟨⟨t.val-2, by have := t.isLt; omega⟩, Fin.ext ?_⟩)
  have h' : ¬ t.val-2 < g.val := by omega
  simp [oldPos,h']; omega

theorem max_iff {k : ℕ} (g : Slot k) (w : Word k) (t : Fin (2*(k+1))) :
    insertPair g w t = Fin.last k ↔ t = atGap g ∨ t = nextGap g := by
  constructor
  · intro h
    rcases positions g t with e|e|⟨a,rfl⟩
    · exact Or.inl e
    · exact Or.inr e
    · simp at h
  · rintro (rfl|rfl) <;> simp

theorem old_count {k : ℕ} (g : Slot k) (w : Word k) (c : Fin k) :
    (univ.filter fun t => insertPair g w t = c.castSucc).card =
      (univ.filter fun t => w t = c).card := by
  classical
  let e : Fin (2*k) ↪ Fin (2*(k+1)) := ⟨oldPos g, (oldPos_strict g).injective⟩
  have eq : (univ.filter fun t => insertPair g w t = c.castSucc) =
      (univ.filter fun t => w t = c).map e := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      rcases positions g t with rfl|rfl|⟨a,rfl⟩
      · exact (Fin.castSucc_ne_last c ((insert_gap g w).symm.trans h).symm).elim
      · exact (Fin.castSucc_ne_last c ((insert_next g w).symm.trans h).symm).elim
      · exact ⟨a, by simpa using h, rfl⟩
    · rintro ⟨a,h,rfl⟩; change insertPair g w (oldPos g a) = _; simp [h]
  rw [eq,card_map]

theorem lift_valid {k : ℕ} (g : Slot k) (w : Word k) :
    IsStirlingPermutation (insertPair g w) ↔ IsStirlingPermutation w := by
  constructor
  · intro h
    refine ⟨fun c => (old_count g w c).symm.trans (h.1 c.castSucc), ?_⟩
    intro i j l hij hjl he
    have z := h.2 _ _ _ (oldPos_strict g hij) (oldPos_strict g hjl) (by simpa using he)
    simpa using z
  · rintro ⟨hc, hn⟩
    constructor
    · intro c
      refine Fin.lastCases ?_ (fun x => ?_) c
      · classical
        have eq : (univ.filter fun t => insertPair g w t = Fin.last k) = {atGap g, nextGap g} := by
          ext t; simp [max_iff]
        have ne : atGap g ≠ nextGap g := by
          intro h; have := congrArg Fin.val h; simp [atGap,nextGap] at this
        simp [eq,ne]
      · exact (old_count g w x).trans (hc x)
    · intro i j l hij hjl eq
      by_cases hm : insertPair g w i = Fin.last k
      · have hl : insertPair g w l = Fin.last k := eq ▸ hm
        have hm' := (max_iff g w i).mp hm
        have hl' := (max_iff g w l).mp hl
        change i.val < j.val at hij
        change j.val < l.val at hjl
        rcases hm' with rfl|rfl <;> rcases hl' with rfl|rfl <;>
          simp [atGap,nextGap] at hij hjl <;> omega
      have hlm : insertPair g w l ≠ Fin.last k := eq ▸ hm
      obtain ⟨a,rfl⟩ : ∃ a, i = oldPos g a := by
        rcases positions g i with rfl|rfl|h <;> first | exact h | simp at hm
      obtain ⟨c,rfl⟩ : ∃ a, l = oldPos g a := by
        rcases positions g l with rfl|rfl|h <;> first | exact h | simp at hlm
      rcases positions g j with rfl|rfl|⟨b,rfl⟩
      · simp
      · simp
      · simpa using hn a b c ((oldPos_strict g).lt_iff_lt.mp hij)
          ((oldPos_strict g).lt_iff_lt.mp hjl) (by simpa using eq)

def grow {k : ℕ} (wg : ValidWord k × Slot k) : ValidWord (k+1) :=
  ⟨insertPair wg.2 wg.1.val, (lift_valid _ _).mpr wg.1.property⟩

theorem grow_bijective (k : ℕ) : Function.Bijective (@grow k) := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,g⟩ ⟨⟨b,hb⟩,h⟩ eq
    have e : insertPair g a = insertPair h b := congrArg Subtype.val eq
    have le₁ : h.val ≤ g.val := by
      have z := (max_iff h b (atGap g)).mp (by rw [← e]; simp)
      rcases z with z|z <;> have q := congrArg Fin.val z <;> simp [atGap,nextGap] at q <;> omega
    have le₂ : g.val ≤ h.val := by
      have z := (max_iff g a (atGap h)).mp (by rw [e]; simp)
      rcases z with z|z <;> have q := congrArg Fin.val z <;> simp [atGap,nextGap] at q <;> omega
    obtain rfl : g = h := Fin.ext (by omega)
    have ab : a = b := funext fun t => by
      have := congrFun e (oldPos g t); simpa using this
    subst b; rfl
  · rintro ⟨v,hv⟩
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (hv.1 (Fin.last k))
    have step : ∀ t, v t = Fin.last k ↔ t = a ∨ t = b := by
      intro t; simpa [Finset.ext_iff] using Finset.ext_iff.mp he t
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (by simpa [Finset.pair_comm] using he)
        (fun t => (step t).trans or_comm) (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
    have consecutive : b.val = a.val+1 := by
      by_contra hn
      have h₁ : a.val < b.val := hlt
      let j : Fin (2*(k+1)) := ⟨a.val+1, by have := b.isLt; omega⟩
      have h₂ : a < j := by change a.val < a.val+1; omega
      have h₃ : j < b := by change a.val+1 < b.val; omega
      have va := (step a).mpr (Or.inl rfl)
      have vb := (step b).mpr (Or.inr rfl)
      have z := hv.2 a j b h₂ h₃ (va.trans vb.symm)
      rw [va] at z; exact (not_lt_of_ge (Fin.le_last (v j))) z
    let g : Slot k := ⟨a.val, by have := b.isLt; omega⟩
    have ga : atGap g = a := Fin.ext rfl
    have gb : nextGap g = b := Fin.ext consecutive.symm
    have small (t : Fin (2*k)) : (v (oldPos g t)).val < k := by
      have z : v (oldPos g t) ≠ Fin.last k := by
        intro hh
        rcases (step _).mp hh with H|H <;> have q := congrArg Fin.val H <;>
          simp only [oldPos,g] at q <;> split at q <;> omega
      have hb := (v (oldPos g t)).isLt
      by_contra hn; apply z; exact Fin.ext (by change _ = k; omega)
    let w : Word k := fun t => ⟨(v (oldPos g t)).val, small t⟩
    have e : insertPair g w = v := by
      funext t
      rcases positions g t with rfl|rfl|⟨t,rfl⟩
      · rw [insert_gap,ga]; exact ((step a).mpr (Or.inl rfl)).symm
      · rw [insert_next,gb]; exact ((step b).mpr (Or.inr rfl)).symm
      · rw [insert_old]; rfl
    exact ⟨(⟨w,(lift_valid g w).mp (e ▸ hv)⟩,g),Subtype.ext e⟩

noncomputable def growEquiv (k : ℕ) : (ValidWord k × Slot k) ≃ ValidWord (k+1) :=
  Equiv.ofBijective grow (grow_bijective k)

end StirlingEta

/-! An insertion preserves the statistic at a descent gap and adds one otherwise. -/

open OMA.S_mo_308107 Finset
namespace StirlingEta

def symbol {k : ℕ} (w : Word k) (j : ℕ) : ℕ :=
  if h : 0 < j ∧ j ≤ 2*k then (w ⟨j-1, by omega⟩).val+1 else 0

theorem symbol_le {k : ℕ} (w : Word k) (j : ℕ) : symbol w j ≤ k := by
  unfold symbol
  split
  · have := (w ⟨j-1, by omega⟩).isLt; omega
  · omega

def Drop {k : ℕ} (w : Word k) (j : ℕ) : Prop := symbol w (j+1) < symbol w j
instance {k : ℕ} {w : Word k} {j : ℕ} : Decidable (Drop w j) := inferInstanceAs (Decidable (_ < _))

def drops {k : ℕ} (w : Word k) := (range (2*k+1)).filter (Drop w)
def stat {k : ℕ} (w : Word k) := (drops w).card

theorem drop_internal {k : ℕ} (w : Word k) {i j : Fin (2*k)} (eq : j.val = i.val+1) :
    Drop w j.val ↔ w j < w i := by
  have a : 0 < j.val ∧ j.val ≤ 2*k := by have := j.isLt; omega
  have b : 0 < j.val+1 ∧ j.val+1 ≤ 2*k := by have := j.isLt; omega
  have c : j.val-1 = i.val := by omega
  change Drop w j.val ↔ (w j).val < (w i).val
  simp [Drop,symbol,a,b,c]

theorem stat_eq {k : ℕ} (w : Word k) : stat w = descents w := by
  classical
  have internal :
      ((univ : Finset (Fin (2*k) × Fin (2*k))).filter fun ij =>
        ij.2.val = ij.1.val+1 ∧ w ij.2 < w ij.1).card =
        ((range (2*k)).filter (Drop w)).card := by
    apply card_bij (fun ij _ => ij.2.val)
    · intro ij h
      obtain ⟨eq,lt⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_range.mpr ij.2.isLt,(drop_internal w eq).mpr lt⟩
    · intro a ha b hb h
      obtain ⟨ea,_⟩ := (mem_filter.mp ha).2
      obtain ⟨eb,_⟩ := (mem_filter.mp hb).2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
    · intro j h
      have hj := mem_range.mp (mem_filter.mp h).1
      have hd := (mem_filter.mp h).2
      have hj0 : j ≠ 0 := by rintro rfl; simp [Drop, symbol] at hd
      let i : Fin (2*k) := ⟨j-1,by omega⟩
      let l : Fin (2*k) := ⟨j,hj⟩
      have eq : l.val = i.val+1 := by dsimp [i,l]; omega
      exact ⟨(i,l),mem_filter.mpr ⟨mem_univ _,eq,(drop_internal w eq).mp hd⟩,rfl⟩
  rw [descents,← internal.symm]
  unfold stat drops
  rw [range_add_one,filter_insert]
  by_cases h : k=0
  · subst k; simp [Drop,symbol]
  · have he : Drop w (2*k) := by
      simp [Drop,symbol,show 0<2*k by omega]
    have hn : 2*k ∉ (range (2*k)).filter (Drop w) := by simp
    simp [h,he,hn,Nat.add_comm]

theorem symbol_left {k : ℕ} (g : Slot k) (w : Word k) {j : ℕ} (hj : j ≤ g.val) :
    symbol (insertPair g w) j = symbol w j := by
  by_cases z : j=0
  · subst j; simp [symbol]
  have h : 0 < j ∧ j ≤ 2*k := by have := g.isLt; omega
  have h' : 0 < j ∧ j ≤ 2*(k+1) := by omega
  have a : j-1 < g.val := by omega
  simp [symbol,h,h',insertPair,a]

theorem symbol_middle {k : ℕ} (g : Slot k) (w : Word k) {j : ℕ}
    (lo : g.val < j) (hi : j ≤ g.val+2) :
    symbol (insertPair g w) j = k+1 := by
  have h : 0 < j ∧ j ≤ 2*(k+1) := by have := g.isLt; omega
  have a : ¬j-1 < g.val := by omega
  have b : j-1 < g.val+2 := by omega
  simp [symbol,h,insertPair,a,b]

theorem symbol_right {k : ℕ} (g : Slot k) (w : Word k) {j : ℕ} (hj : g.val < j) :
    symbol (insertPair g w) (j+2) = symbol w j := by
  by_cases h : j ≤ 2*k
  · have h₁ : 0 < j ∧ j ≤ 2*k := by omega
    have h₂ : 0 < j+2 ∧ j+2 ≤ 2*(k+1) := by omega
    have a : ¬j+2-1 < g.val := by omega
    have b : ¬j+2-1 < g.val+2 := by omega
    simp only [symbol,dif_pos h₁,dif_pos h₂,insertPair,dif_neg a,dif_neg b,Fin.val_castSucc, show j+2-1-2 = j-1 by omega]
  · simp [symbol,h, show ¬ j+2 ≤ 2*(k+1) by omega]

def shift (g j : ℕ) := if j < g then j else j+2

theorem shift_inj (g : ℕ) : Function.Injective (shift g) := by
  intro i j e; unfold shift at e; split at e <;> split at e <;> omega

theorem drop_shift {k : ℕ} (g : Slot k) (w : Word k) {j : ℕ} (hj : j ≠ g.val) :
    Drop (insertPair g w) (shift g.val j) ↔ Drop w j := by
  by_cases h : j < g.val
  · simp only [shift,if_pos h,Drop,symbol_left g w (show j+1 ≤ g.val by omega),
      symbol_left g w (Nat.le_of_lt h)]
  · have lo : g.val < j := by omega
    simp only [shift,if_neg h,Drop,show j+2+1=j+1+2 by omega,
      symbol_right g w (show g.val < j+1 by omega),symbol_right g w lo]

theorem inserted_drops {k : ℕ} (g : Slot k) (w : Word k) :
    drops (insertPair g w) =
      insert (g.val+2) (((drops w).erase g.val).image (shift g.val)) := by
  classical
  have first : ¬Drop (insertPair g w) g.val := by
    rw [Drop,symbol_left g w le_rfl,symbol_middle g w (by omega) (by omega)]
    have := symbol_le w g.val; omega
  have middle : ¬Drop (insertPair g w) (g.val+1) := by
    simp only [Drop,symbol_middle g w (j:=g.val+1+1) (by omega) (by omega),
      symbol_middle g w (j:=g.val+1) (by omega) (by omega),lt_self_iff_false,not_false_eq_true]
  have last : Drop (insertPair g w) (g.val+2) := by
    rw [Drop,show g.val+2+1=g.val+1+2 by omega,symbol_right g w (by omega),
      symbol_middle g w (by omega) (by omega)]
    have := symbol_le w (g.val+1); omega
  ext j
  simp only [drops,mem_filter,mem_range,mem_insert,mem_image,mem_erase]
  constructor
  · rintro ⟨hj,hd⟩
    by_cases b : j < g.val
    · exact Or.inr ⟨j,⟨by omega,by omega,(drop_shift g w (by omega : j ≠ g.val)).mp
        (by simpa [shift,b] using hd)⟩,by simp [shift,b]⟩
    by_cases b₀ : j=g.val
    · subst j; exact (first hd).elim
    by_cases b₁ : j=g.val+1
    · subst j; exact (middle hd).elim
    by_cases b₂ : j=g.val+2
    · exact Or.inl b₂
    have sj : shift g.val (j-2) = j := by simp [shift,show ¬j-2<g.val by omega]; omega
    exact Or.inr ⟨j-2,⟨by omega,by omega,(drop_shift g w (by omega : j-2 ≠ g.val)).mp (by rw [sj]; exact hd)⟩,sj⟩
  · rintro (rfl|⟨i,⟨hi,hr,hd⟩,rfl⟩)
    · exact ⟨by have := g.isLt; omega,last⟩
    · exact ⟨by unfold shift; split <;> omega,(drop_shift g w hi).mpr hd⟩

theorem stat_insert {k : ℕ} (g : Slot k) (w : Word k) :
    stat (insertPair g w) = if g.val ∈ drops w then stat w else stat w + 1 := by
  classical
  unfold stat
  rw [inserted_drops,card_insert_of_notMem,card_image_of_injective _ (shift_inj _)]
  · split
    · rename_i h
      have := card_erase_add_one h; omega
    · rename_i h; rw [erase_eq_of_notMem h]
  · simp only [mem_image,mem_erase,not_exists]
    rintro j ⟨⟨h,_⟩,eq⟩; unfold shift at eq; split at eq <;> omega

theorem stat_bound {k : ℕ} (w : ValidWord k) : stat w.val ≤ k := by
  induction k with
  | zero => simp [stat_eq,descents]
  | succ k ih =>
    obtain ⟨⟨a,g⟩,rfl⟩ := (grow_bijective k).surjective w
    change stat (insertPair g a.val) ≤ k+1
    rw [stat_insert]; have := ih a; split <;> omega

end StirlingEta

/-! The binomially weighted descent count satisfies the Stirling recurrence. -/

open OMA.S_mo_308107 Finset
namespace StirlingEta

noncomputable def total (k : ℕ) (f : ℕ → ℕ) : ℕ := by
  classical exact ∑ w : ValidWord k, f (stat w.val)

noncomputable instance : Unique (ValidWord 0) where
  default := ⟨fun i => Fin.elim0 i, ⟨fun c => Fin.elim0 c, fun i => Fin.elim0 i⟩⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

theorem total_zero (f : ℕ → ℕ) : total 0 f = f 0 := by
  classical
  simp [total,stat_eq,descents]

theorem positive_stat {k : ℕ} (w : ValidWord (k+1)) : 0 < stat w.val := by
  rw [stat_eq,descents]; simp

theorem one_grow {k : ℕ} (w : ValidWord k) (f : ℕ → ℕ) :
    (∑ g : Slot k, f (stat (insertPair g w.val))) =
    stat w.val * f (stat w.val) + (2*k+1-stat w.val) * f (stat w.val+1) := by
  classical
  have hc : ((univ : Finset (Slot k)).filter fun g => g.val ∈ drops w.val).card = stat w.val := by
    unfold stat
    apply card_bij (fun g _ => g.val)
    · intro g h; exact (mem_filter.mp h).2
    · intro a _ b _ e; exact Fin.ext e
    · intro n hn
      have ht := mem_range.mp (mem_filter.mp hn).1
      exact ⟨⟨n,ht⟩,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  have hn : ((univ : Finset (Slot k)).filter fun g => g.val ∉ drops w.val).card =
      2*k+1-stat w.val := by
    have := card_filter_add_card_filter_not (s:=(univ : Finset (Slot k)))
      (p:=fun g => g.val ∈ drops w.val)
    simp only [hc,card_univ,Fintype.card_fin] at this; omega
  simp_rw [stat_insert,apply_ite f]
  rw [sum_ite]
  simp [hc,hn]

theorem total_succ (k : ℕ) (f : ℕ → ℕ) :
    total (k+1) f = total k (fun d => d*f d + (2*k+1-d)*f (d+1)) := by
  classical
  unfold total
  rw [← (growEquiv k).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  exact one_grow w f

def chooseShift (m d n : ℕ) := (n+m-d).choose m

theorem choose_step (m d n : ℕ) (hd : d ≤ m) :
    d*chooseShift (m+2) d (n+1) + (m+1-d)*chooseShift (m+2) (d+1) (n+1) =
    d*chooseShift (m+2) d n + (m+1-d)*chooseShift (m+2) (d+1) n +
      (n+1)*chooseShift m d (n+1) := by
  let N := n+1+m-d
  have hN : N+d = n+1+m := by dsimp [N]; omega
  let q := m+1-d
  have hq : q+d = m+1 := by dsimp [q]; omega
  change d * (n+1+(m+2)-d).choose (m+2) + q * (n+1+(m+2)-(d+1)).choose (m+2) =
    d * (n+(m+2)-d).choose (m+2) + q * (n+(m+2)-(d+1)).choose (m+2) +
      (n+1)*N.choose m
  rw [show n+1+(m+2)-d = N+2 by omega,show n+1+(m+2)-(d+1) = N+1 by omega,
      show n+(m+2)-d = N+1 by omega,show n+(m+2)-(d+1) = N by omega]
  have hc := Nat.add_one_mul_choose_eq N m
  rw [Nat.choose_succ_succ] at hc
  have h₁ := congrArg (fun t => t * N.choose m) hN
  have h₂ := congrArg (fun t => t * N.choose (m+1)) hq
  rw [Nat.choose_succ_succ (N+1) (m+1),Nat.choose_succ_succ N (m+1),
      Nat.choose_succ_succ N m]
  nlinarith only [hc,h₁,h₂]

theorem worpitzky (k n : ℕ) :
    total k (fun d => chooseShift (2*k) d n) = (n+k).stirlingSecond n := by
  induction k generalizing n with
  | zero => simp [total_zero,chooseShift,Nat.stirlingSecond_self]
  | succ k ih =>
    induction n with
    | zero =>
      classical
      rw [total]
      simp only [Nat.zero_add,Nat.stirlingSecond_succ_zero]
      apply sum_eq_zero
      intro w _
      have hd := positive_stat w
      exact Nat.choose_eq_zero_of_lt (by omega)
    | succ n inner =>
      have step :
          total (k+1) (fun d => chooseShift (2*(k+1)) d (n+1)) =
          total (k+1) (fun d => chooseShift (2*(k+1)) d n) +
          (n+1) * total k (fun d => chooseShift (2*k) d (n+1)) := by
        classical
        rw [total_succ,total_succ]
        unfold total
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        simpa only [Nat.mul_add,Nat.mul_one] using choose_step (2*k) (stat w.val) n (by have := stat_bound w; omega)
      rw [step,inner,ih]
      rw [show n+1+(k+1) = (n+1+k)+1 by omega,Nat.stirlingSecond_succ_succ,
        show n+(k+1) = n+1+k by omega]
      omega

end StirlingEta

/-! Interpreting the binomial coefficients as polynomials gives the generating series. -/

open OMA.S_mo_308107 Finset Polynomial
open scoped Classical
namespace StirlingEta
noncomputable section

def binPoly (m d : ℕ) : ℝ[X] :=
  C ((m.factorial : ℝ)⁻¹) * ∏ r ∈ range m, (X+C ((r : ℝ)+1-(d:ℝ)))

theorem bin_eval (m d n : ℕ) (hd : d ≤ m) :
    (binPoly m d).eval (n : ℝ) = (chooseShift m d n : ℝ) := by
  simp only [binPoly,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  by_cases h : d ≤ n
  · have eq : ∀ r : ℕ, (n:ℝ)+((r:ℝ)+1-d) = ((n-d+1+r:ℕ):ℝ) := by
      intro r; push_cast [Nat.cast_sub h]; ring
    simp_rw [eq]
    rw [← Nat.cast_prod,← Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.cast_mul,show n-d+m = n+m-d by omega]
    simp [chooseShift, Nat.factorial_ne_zero]
  · have idx : n+(d-n-1)+1=d := by omega
    have z : ∏ r ∈ range m, ((n:ℝ)+((r:ℝ)+1-d)) = 0 := by
      apply prod_eq_zero (i:=d-n-1) (mem_range.mpr (by omega))
      have eh : (n:ℝ)+((d-n-1:ℕ):ℝ)+1=(d:ℝ) := by exact_mod_cast idx
      linarith
    rw [z,mul_zero]
    simp [chooseShift,Nat.choose_eq_zero_of_lt (show n+m-d < m by omega)]

theorem desc_sum (k : ℕ) :
    descentPolynomial k = ∑ w : ValidWord k, (X : ℝ[X]) ^ stat w.val := by
  classical
  unfold descentPolynomial
  rw [sum_subtype _ (p:=@IsStirlingPermutation k) (F:=(inferInstance : Fintype (ValidWord k))) (fun x => by simp) (fun x => (X : ℝ[X])^descents x)]
  simp_rw [stat_eq]

theorem diag_sum (k : ℕ) :
    diagonalPolynomial k = ∑ w : ValidWord k, binPoly (2*k) (stat w.val) := by
  classical
  unfold diagonalPolynomial
  rw [desc_sum]
  simp only [finsetSum_coeff,coeff_X_pow,div_eq_mul_inv,map_mul,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single (stat w.val)]
  · simp [binPoly]
  · intro d _ h; simp [h]
  · intro h; exact (h (mem_range.mpr (by have := stat_bound w; omega))).elim

theorem diag_eval (k n : ℕ) :
    (diagonalPolynomial k).eval (n : ℝ) = ((n+k).stirlingSecond n : ℝ) := by
  classical
  rw [diag_sum,eval_finsetSum,← worpitzky,total,Nat.cast_sum]
  exact sum_congr rfl fun w _ => bin_eval _ _ _ (by have := stat_bound w; omega)

theorem bin_hasSum (m d : ℕ) (hd : d ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n => (chooseShift m d n : ℝ)*t^n) (t^d/(1-t)^(m+1)) := by
  rw [← hasSum_nat_add_iff' d]
  have z : ∑ i ∈ range d, (chooseShift m d i : ℝ)*t^i = 0 := by
    apply sum_eq_zero; intro i hi
    have h := mem_range.mp hi
    simp [chooseShift,Nat.choose_eq_zero_of_lt (show i+m-d < m by omega)]
  rw [z,sub_zero]
  have H := (hasSum_choose_mul_geometric_of_norm_lt_one m (r:=t) (by simpa using ht)).mul_right (t^d)
  simpa [chooseShift,pow_add,show ∀ i, i+d+m-d=i+m by intro; omega,mul_assoc,div_eq_mul_inv,mul_comm,mul_left_comm] using H

theorem stirling_hasSum (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => ((n+k).stirlingSecond n : ℝ)*t^n)
      ((descentPolynomial k).eval t/(1-t)^(2*k+1)) := by
  classical
  have H := hasSum_sum (s:=(univ : Finset (ValidWord k))) (fun w _ =>
    bin_hasSum (2*k) (stat w.val) (by have := stat_bound w; omega) ht)
  simp only [desc_sum,eval_finsetSum,eval_pow,eval_X,sum_div]
  convert H using 1
  funext n
  rw [← worpitzky,total,Nat.cast_sum,sum_mul]

theorem poly_nat_ext {p q : ℝ[X]} (h : ∀ n : ℕ, p.eval (n : ℝ) = q.eval (n : ℝ)) : p=q :=
  p.eq_of_infinite_eval_eq q ((Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
    (by rintro _ ⟨n,rfl⟩; exact h n))

theorem bin_degree (m d : ℕ) : (binPoly m d).natDegree ≤ m := by
  unfold binPoly
  refine (natDegree_mul_le.trans ?_)
  have h := natDegree_prod_le (range m) (fun r : ℕ => (X : ℝ[X])+C ((r:ℝ)+1-d))
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one] at h
  simpa using h

theorem diag_degree (k : ℕ) : (diagonalPolynomial k).natDegree ≤ 2*k := by
  classical
  rw [diag_sum]
  exact natDegree_sum_le_of_forall_le _ _ (fun w _ => bin_degree _ _)

end
end StirlingEta

/-! Alternating polynomial sums are characterized by Q(x) + Q(x+1) = P(x). -/

open Polynomial Finset OMA.S_mo_308107
open scoped Classical
namespace StirlingEta
noncomputable section

/-- A polynomial primitive for the alternating-sum operator. -/
def Halves (p q : ℝ[X]) : Prop := ∀ x : ℝ, q.eval x + q.eval (x+1) = p.eval x

def realBern (n : ℕ) : ℝ[X] := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)

theorem bern_shift (j : ℕ) (x : ℝ) :
    bernoulliFun (j+1) (1+x) = bernoulliFun (j+1) x + ((j:ℝ)+1)*x^j := by
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X (j+1))
  simpa [bernoulliFun,Polynomial.map_comp,nsmul_eq_mul] using h

def eulerHalf (j : ℕ) : ℝ[X] :=
  C ((2:ℝ)^j/((j:ℝ)+1)) *
    ((realBern (j+1)).comp (C (1/2)*(X+1)) - (realBern (j+1)).comp (C (1/2)*X))

theorem eulerHalf_eval (j : ℕ) (x : ℝ) :
    (eulerHalf j).eval x = (2:ℝ)^j/((j:ℝ)+1) *
      (bernoulliFun (j+1) ((1/2)*(x+1))-bernoulliFun (j+1) ((1/2)*x)) := by
  simp [eulerHalf,realBern,bernoulliFun,eval_comp]

theorem half_power (j : ℕ) : Halves (X^j) (eulerHalf j) := by
  intro x
  rw [eulerHalf_eval,eulerHalf_eval,show (1/2:ℝ)*(x+1+1)=1+(1/2)*x by ring,
    bern_shift,eval_pow,eval_X]
  have pow : (2:ℝ)^j*((1/2)*x)^j=x^j := by rw [←mul_pow]; ring_nf
  have ne : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination ((j:ℝ)+1)*pow

theorem euler_zero (j : ℕ) :
    (eulerHalf j).eval 0 = (if j=0 then 1 else 0)-etaValue j := by
  rw [eulerHalf_eval]
  simp only [zero_add,mul_one,mul_zero,one_div,bernoulliFun_eval_half,bernoulliFun_eval_zero]
  have hz : etaValue j = (1-(2:ℝ)^(j+1)) * (-(bernoulli' (j+1):ℝ)/((j:ℝ)+1)) := by
    unfold etaValue
    rw [riemannZeta_neg_nat_eq_bernoulli']
    have h : (1-(2:ℂ)^(j+1))*(-(bernoulli' (j+1):ℂ)/((j:ℂ)+1)) =
        (((1-(2:ℝ)^(j+1))*(-(bernoulli' (j+1):ℝ)/((j:ℝ)+1)):ℝ):ℂ) := by push_cast; rfl
    rw [h]; rfl
  rw [hz]
  by_cases h : j=0
  · subst j; norm_num [_root_.bernoulli_one,bernoulli'_one]
  · rw [if_neg h,zero_sub,← bernoulli_eq_bernoulli'_of_ne_one (by omega : j+1≠1)]
    rw [pow_succ]
    have n : (j:ℝ)+1 ≠ 0 := by positivity
    have t : (2:ℝ)^j ≠ 0 := by positivity
    field_simp; ring

theorem halves_add {p q a b : ℝ[X]} (hp : Halves p a) (hq : Halves q b) :
    Halves (p+q) (a+b) := by
  intro x; simp only [eval_add]; linarith [hp x,hq x]

theorem halves_scale (c : ℝ) {p q : ℝ[X]} (h : Halves p q) :
    Halves (C c*p) (C c*q) := by
  intro x; simp only [eval_mul,eval_C]; rw [← mul_add,h x]

theorem exists_half (p : ℝ[X]) : ∃ q, Halves p q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,halves_add ha hb⟩
  | monomial n a =>
    exact ⟨_, by simpa [C_mul_X_pow_eq_monomial] using halves_scale a (half_power n)⟩

def primitive (p : ℝ[X]) : ℝ[X] := (exists_half p).choose
def alt (p : ℝ[X]) : ℝ := (primitive p).eval 0

theorem prim_halves (p : ℝ[X]) : Halves p (primitive p) := (exists_half p).choose_spec

theorem alt_of_halves {p q : ℝ[X]} (h : Halves p q) : alt p = q.eval 0 := by
  let r := primitive p - q
  have hz (x : ℝ) : r.eval x + r.eval (x+1) = 0 := by
    simp only [r,eval_sub]; linarith [prim_halves p x,h x]
  have two (n : ℕ) : r.eval (2*(n:ℝ)) = r.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show (2:ℝ)*(n+1) = 2*n+1+1 by ring]
      linarith [hz (2*n+1),hz (2*n)]
  have inj : Function.Injective (fun n : ℕ => (2:ℝ)*n) := by
    intro a b hab; exact_mod_cast (by linarith : (a:ℝ)=(b:ℝ))
  have eq : r = C (r.eval 0) :=
    r.eq_of_infinite_eval_eq _ ((Set.infinite_range_of_injective inj).mono
      (by rintro _ ⟨n,rfl⟩; simpa using two n))
  have e : r.eval 1 = r.eval 0 := by simpa using congrArg (fun p : ℝ[X] => p.eval 1) eq
  have z := hz 0
  simp only [zero_add] at z
  change (primitive p).eval 0 = q.eval 0
  have zr : r.eval 0 = 0 := by linarith
  simpa [r,sub_eq_zero] using zr

theorem alt_add (p q : ℝ[X]) : alt (p+q) = alt p+alt q := by
  simpa [alt] using alt_of_halves (halves_add (prim_halves p) (prim_halves q))

theorem alt_scale (c : ℝ) (p : ℝ[X]) : alt (C c*p) = c*alt p := by
  simpa [alt] using alt_of_halves (halves_scale c (prim_halves p))

theorem alt_zero : alt 0 = 0 := by
  simpa using (alt_of_halves (p:=0) (q:=0) (by intro x; simp))

theorem alt_sum {α : Type*} (s : Finset α) (p : α → ℝ[X]) :
    alt (∑ i ∈ s, p i) = ∑ i ∈ s, alt (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [alt_zero]
  | @insert i s hi ih => simp [hi,alt_add,ih]

theorem alt_shift (p : ℝ[X]) : alt p + alt (p.comp (X+1)) = p.eval 0 := by
  have h : Halves (p.comp (X+1)) ((primitive p).comp (X+1)) := by
    intro x; simpa [eval_comp] using prim_halves p (x+1)
  rw [alt_of_halves h]
  simpa [alt,eval_comp] using prim_halves p 0

theorem alt_power (j : ℕ) : alt (X^j) = (if j=0 then 1 else 0) - etaValue j :=
  (alt_of_halves (half_power j)).trans (euler_zero j)

end
end StirlingEta

/-! Evaluation on the shifted binomial basis connects the two calculations. -/

open OMA.S_mo_308107 Finset Polynomial
open scoped Classical
namespace StirlingEta
noncomputable section

theorem bin_translate (m d : ℕ) (h : d+1 ≤ m) :
    (binPoly m (d+1)).comp (X+1) = binPoly m d := by
  apply poly_nat_ext
  intro n
  simp only [eval_comp,eval_add,eval_X,eval_one]
  rw [← Nat.cast_succ,bin_eval _ _ _ h,bin_eval _ _ _ (by omega)]
  unfold chooseShift
  rw [show n+1+m-(d+1)=n+m-d by omega]

theorem bin_pascal (m : ℕ) : binPoly (m+1) 0 = binPoly m 0 + binPoly (m+1) 1 := by
  apply poly_nat_ext
  intro n
  rw [eval_add,bin_eval _ _ _ (by omega),bin_eval _ _ _ (by omega),bin_eval _ _ _ (by omega)]
  unfold chooseShift
  simp [show n+(m+1) = n+m+1 by omega,Nat.choose_succ_succ]

theorem alt_bin_next (m d : ℕ) (h : d+1 ≤ m) :
    alt (binPoly m (d+1)) = - alt (binPoly m d) := by
  have hz : (binPoly m (d+1)).eval 0 = 0 := by
    rw [← Nat.cast_zero (R:=ℝ),bin_eval _ _ _ h]
    simp [chooseShift,Nat.choose_eq_zero_of_lt (show m-(d+1) < m by omega)]
  have e := alt_shift (binPoly m (d+1))
  rw [bin_translate _ _ h,hz] at e; linarith

theorem alt_bin_first (m : ℕ) : alt (binPoly m 0) = 1 / (2:ℝ)^(m+1) := by
  induction m with
  | zero =>
    have h : Halves (binPoly 0 0) (C (1/2)) := by intro x; norm_num [binPoly]
    rw [alt_of_halves h]; norm_num
  | succ m ih =>
    have e := congrArg alt (bin_pascal m)
    rw [alt_add,alt_bin_next (m+1) 0 (by omega),ih] at e
    rw [pow_succ (2:ℝ) (m+1), ← div_div]
    linarith

theorem alt_bin (m d : ℕ) (h : d ≤ m) :
    alt (binPoly m d) = (-1:ℝ)^d / 2^(m+1) := by
  induction d with
  | zero => simpa using alt_bin_first m
  | succ d ih => rw [alt_bin_next _ _ h,ih (by omega),pow_succ]; ring

theorem alt_diagonal (k : ℕ) :
    alt (diagonalPolynomial k) = (descentPolynomial k).eval (-1) / 2^(2*k+1) := by
  rw [diag_sum,alt_sum,desc_sum,eval_finsetSum,sum_div]
  apply sum_congr rfl
  intro w _
  simpa using alt_bin (2*k) (stat w.val) (by have := stat_bound w; omega)

theorem alt_coeff (p : ℝ[X]) (m : ℕ) (h : p.natDegree ≤ m) :
    alt p = p.coeff 0 - ∑ j ∈ range (m+1), p.coeff j * etaValue j := by
  calc
    alt p = alt (∑ j ∈ range (m+1), C (p.coeff j)*X^j) :=
      congrArg alt (p.as_sum_range_C_mul_X_pow' (by omega))
    _ = _ := by
      rw [alt_sum]
      simp_rw [alt_scale,alt_power,mul_sub]
      rw [sum_sub_distrib]
      simp [mul_ite]

theorem signed_eta (k : ℕ) (hk : 0 < k) :
    (descentPolynomial k).eval (-1) =
      -(2:ℝ)^(2*k+1) * ∑ j ∈ range (2*k+1), (diagonalPolynomial k).coeff j * etaValue j := by
  have hz : (diagonalPolynomial k).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    have h := diag_eval k 0
    cases k with
    | zero => omega
    | succ k => simpa [Nat.stirlingSecond_succ_zero] using h
  have e := alt_coeff (diagonalPolynomial k) (2*k) (diag_degree k)
  rw [alt_diagonal,hz,zero_sub] at e
  have out := (div_eq_iff (by positivity : (2:ℝ)^(2*k+1) ≠ 0)).mp e
  rw [out]; ring

end
end StirlingEta

theorem OMA.solution : type_of% @OMA.S_mo_308107.main := by
  intro k hk
  exact ⟨StirlingEta.diag_eval k, fun _ ht => StirlingEta.stirling_hasSum k ht, StirlingEta.signed_eta k hk⟩
