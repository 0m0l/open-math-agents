import OMAStatements.S_mo_448515
import Mathlib

open OMA.S_mo_448515

namespace OMA.P_mo_448515

abbrev D {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int) (i : Fin m) :=
  intDot l (F.root i)

instance {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int) (i : Fin m) :
    Decidable (parabolicSet F l i) := inferInstanceAs (Decidable (0 ≤ D F l i))
instance {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int) (i : Fin m) :
    Decidable (leviSet F l i) := inferInstanceAs (Decidable (D F l i = 0))

lemma sum_eq {r : Nat} (f : Fin r → Int) : finSumInt f = ∑ i, f i := by
  induction r with
  | zero => simp [finSumInt]
  | succ r ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]

lemma dot_neg {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int)
    (i j : Fin m) (h : ∀ k, F.root j k = -F.root i k) : D F l j = -D F l i := by
  simp only [D, intDot, sum_eq, h, mul_neg, Finset.sum_neg_distrib]

lemma dot_lin {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (a b : Int) (i : Fin m) :
    D F (fun k => a * l k + b * t k) i = a * D F l i + b * D F t i := by
  simp only [D, intDot, sum_eq, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

lemma neg_pair {r m : Nat} (F : FiniteRootSystem r m) (i : Fin m) :
    ∃ j, ∀ l, D F l j = -D F l i := by
  obtain ⟨j,h⟩ := F.negClosed i
  exact ⟨j,fun l => dot_neg F l i j h⟩

lemma assoc_same {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : SameParabolic F l t) : Associate F l t := by
  intro i
  obtain ⟨j,hj⟩ := neg_pair F i
  have a := h i
  have b := h j
  change (0 ≤ D F l i ↔ 0 ≤ D F t i) at a
  change (0 ≤ D F l j ↔ 0 ≤ D F t j) at b
  rw [hj l, hj t] at b
  change D F l i = 0 ↔ D F t i = 0
  omega

lemma conflict {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (hne : ¬ SameParabolic F l t) :
    ∃ i, 0 < D F l i ∧ D F t i < 0 := by
  by_contra! hn
  apply hne
  intro i
  obtain ⟨j,hj⟩ := neg_pair F i
  have a := hn i
  have b := hn j
  rw [hj l, hj t] at b
  have c := h i
  change D F l i = 0 ↔ D F t i = 0 at c
  change 0 ≤ D F l i ↔ 0 ≤ D F t i
  omega

lemma critical {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (hne : ¬ SameParabolic F l t) :
    ∃ a b : Int, 0 < a ∧ 0 < b ∧
    (∀ i, 0 ≤ D F l i → 0 ≤ a * D F l i + b * D F t i) ∧
    (∃ i, 0 < D F l i ∧ a * D F l i + b * D F t i = 0) := by
  classical
  obtain ⟨i,hi⟩ := conflict F l t h hne
  let s := Finset.univ.filter (fun j => 0 < D F l j ∧ D F t j < 0)
  let f := fun j => (D F l j : Rat) / (-(D F t j : Rat))
  have hs : s.Nonempty := ⟨i, by simpa [s] using hi⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image s f hs
  have hp' : 0 < D F l p ∧ D F t p < 0 := by simpa [s] using hp
  refine ⟨-D F t p,D F l p,by omega,hp'.1,?_,⟨p,hp'.1,by ring⟩⟩
  intro j hj
  by_cases hz : D F l j = 0
  · have ht : D F t j = 0 := (h j).mp hz
    simp [hz,ht]
  by_cases ht : 0 ≤ D F t j
  · exact add_nonneg (mul_nonneg (by omega) hj) (mul_nonneg hp'.1.le ht)
  have hh := hmin j (by simp [s]; omega)
  dsimp [f] at hh
  have ha : (0 : Rat) < -(D F t p : Rat) := by exact_mod_cast (show 0 < -D F t p by omega)
  have hb : (0 : Rat) < -(D F t j : Rat) := by exact_mod_cast (show 0 < -D F t j by omega)
  have hc := (div_le_div_iff₀ ha hb).mp hh
  have hd : D F l p * (-D F t j) ≤ D F l j * (-D F t p) := by exact_mod_cast hc
  linarith

lemma qsign {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ i, 0 ≤ D F l i → 0 ≤ a * D F l i + b * D F t i) (i : Fin m) :
    let q := a * D F l i + b * D F t i
    (D F l i = 0 → q = 0) ∧ (D F l i < 0 → q ≤ 0) ∧
    (0 < D F l i → 0 < D F t i → 0 < q) ∧
    (D F l i < 0 → D F t i < 0 → q < 0) := by
  dsimp
  obtain ⟨j,hj⟩ := neg_pair F i
  have hn := hc j
  rw [hj l,hj t] at hn
  have hz := h i
  change D F l i = 0 ↔ D F t i = 0 at hz
  refine ⟨?_,?_,?_,?_⟩
  · intro hl
    simp [hl,hz.mp hl]
  · intro hl
    have hn' := hn (by omega)
    linarith
  · intro hl ht
    exact add_pos (mul_pos ha hl) (mul_pos hb ht)
  · intro hl ht
    exact add_neg (mul_neg_of_pos_of_neg ha hl) (mul_neg_of_pos_of_neg hb ht)

lemma step {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (hne : ¬ SameParabolic F l t) :
    ∃ u, Associate F l u ∧ SomewhatOpposite F l u ∧ StrictIntersectionGrow F t l u := by
  obtain ⟨a,b,ha,hb,hq,i,hi,hiz⟩ := critical F l t h hne
  let q := fun k => a * l k + b * t k
  have hql j : D F q j = a * D F l j + b * D F t j := dot_lin F l t a b j
  classical
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => |D F t j|) ⟨i,Finset.mem_univ i⟩
  let N := |D F t p| + 1
  let u := fun k => N * q k + 1 * t k
  have hu j : D F u j = N * D F q j + D F t j := by rw [dot_lin]; ring
  have hsign j :
      (0 < D F q j → 0 < D F u j) ∧ (D F q j < 0 → D F u j < 0) ∧
      (D F q j = 0 → D F u j = D F t j) := by
    have hbound := hp j (Finset.mem_univ j)
    have hn : 0 < N := by dsimp [N]; have := abs_nonneg (D F t p); omega
    have h1 := le_abs_self (D F t j)
    have h2 := neg_abs_le (D F t j)
    rw [hu]
    refine ⟨?_,?_,?_⟩
    · intro hj
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ D F q j by omega) hn.le
      dsimp [N] at *
      linarith
    · intro hj
      have hm := mul_le_mul_of_nonneg_left (show D F q j ≤ -1 by omega) hn.le
      dsimp [N] at *
      linarith
    · intro hj
      simp [hj]
  have hprop j :
      (D F l j = 0 ↔ D F u j = 0) ∧
      (0 ≤ D F l j → 0 ≤ D F q j) ∧
      (0 ≤ D F u j → 0 ≤ D F q j) ∧
      (D F q j = 0 → ((0 ≤ D F l j ∧ 0 ≤ D F u j) ↔ D F l j = 0)) ∧
      (0 ≤ D F l j → 0 ≤ D F t j → 0 ≤ D F u j) := by
    have h0 := h j
    change D F l j = 0 ↔ D F t j = 0 at h0
    have h1 := hq j
    have h2 := qsign F l t h a b ha hb hq j
    dsimp at h2
    have h3 := hsign j
    rw [hql] at h3
    rw [hql]
    omega
  have hA : Associate F l u := fun j => (hprop j).1
  refine ⟨u,hA,⟨hA,q,fun j => (hprop j).2.1,fun j => (hprop j).2.2.1,
    fun j => (hprop j).2.2.2.1⟩,?_,?_⟩
  · intro j hj
    exact ⟨(hprop j).2.2.2.2 hj.1 hj.2,hj.2⟩
  · obtain ⟨j,hj⟩ := neg_pair F i
    have hti : D F t i < 0 := by
      by_contra! hn
      have hpos := mul_pos ha hi
      have hnon := mul_nonneg hb.le hn
      linarith
    have hz : D F q i = 0 := by rw [hql,hiz]
    have hui := (hsign i).2.2 hz
    refine ⟨j,?_,?_⟩
    · change ¬ (0 ≤ D F l j ∧ 0 ≤ D F t j)
      rw [hj l,hj t]
      omega
    · change 0 ≤ D F u j ∧ 0 ≤ D F t j
      rw [hj u,hj t]
      omega


lemma warm1 {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (rho : Fin r → Int) (hr : IsBorel F rho)
    (hl : ParabolicSub F rho l) (ht : ParabolicSub F rho t) : SameParabolic F l t := by
  intro i
  obtain ⟨j,hj⟩ := neg_pair F i
  have h0 := h i
  have h1 := hr i
  have h2 := hl i
  have h3 := ht i
  have h4 := hl j
  have h5 := ht j
  change D F l i = 0 ↔ D F t i = 0 at h0
  change D F rho i ≠ 0 at h1
  change 0 ≤ D F rho i → 0 ≤ D F l i at h2
  change 0 ≤ D F rho i → 0 ≤ D F t i at h3
  change 0 ≤ D F rho j → 0 ≤ D F l j at h4
  change 0 ≤ D F rho j → 0 ≤ D F t j at h5
  rw [hj rho,hj l] at h4
  rw [hj rho,hj t] at h5
  change 0 ≤ D F l i ↔ 0 ≤ D F t i
  omega

lemma warm2 {r m : Nat} (F : FiniteRootSystem r m) (l t : Fin r → Int)
    (h : Associate F l t) (hm : IsSubmaximal F l) :
    SameParabolic F l t ∨ Opposite F l t := by
  classical
  by_cases hs : SameParabolic F l t
  · exact Or.inl hs
  obtain ⟨a,b,ha,hb,hq,i,hi,hiz⟩ := critical F l t h hs
  let q := fun k => a * l k + b * t k
  have hql j : D F q j = a * D F l j + b * D F t j := dot_lin F l t a b j
  have hsub : ParabolicSub F l q := by
    intro j hj
    change 0 ≤ D F q j
    rw [hql]
    exact hq j hj
  have hnone : ¬ SameParabolic F l q := by
    obtain ⟨j,hj⟩ := neg_pair F i
    intro hh
    have hz := hh j
    change 0 ≤ D F l j ↔ 0 ≤ D F q j at hz
    rw [hj l,hj q,hql,hiz] at hz
    omega
  have hall := (hm.2 q hsub).resolve_left hnone
  right
  refine ⟨h,fun j => ?_⟩
  obtain ⟨k,hk⟩ := neg_pair F j
  have h1 : 0 ≤ D F q j := hall j
  have h2 : 0 ≤ D F q k := hall k
  rw [hk q] at h2
  rw [hql] at h1 h2
  have h0 := h j
  change D F l j = 0 ↔ D F t j = 0 at h0
  change (0 ≤ D F l j ∧ 0 ≤ D F t j) ↔ D F l j = 0
  constructor
  · rintro ⟨hl,ht⟩
    by_contra! hh
    have hpos := mul_pos ha (show 0 < D F l j by omega)
    have hnon := mul_nonneg hb.le ht
    linarith
  · intro hz
    rw [hz,h0.mp hz]
    simp

lemma shared {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int) (i : Fin m) :
    (parabolicSet F l i ∧ ∃ j, (∀ k, F.root j k = -F.root i k) ∧ parabolicSet F l j) ↔
    leviSet F l i := by
  constructor
  · rintro ⟨hi,j,hj,hp⟩
    change 0 ≤ D F l j at hp
    rw [dot_neg F l i j hj] at hp
    change 0 ≤ D F l i at hi
    change D F l i = 0
    omega
  · intro h
    obtain ⟨j,hj⟩ := F.negClosed i
    change D F l i = 0 at h
    refine ⟨?_,j,hj,?_⟩
    · change 0 ≤ D F l i
      omega
    · change 0 ≤ D F l j
      rw [dot_neg F l i j hj,h]
      simp

noncomputable def bad {r m : Nat} (F : FiniteRootSystem r m) (t l : Fin r → Int) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ¬ parabolicSet F l i ∧ parabolicSet F t i)

lemma bad_lt {r m : Nat} (F : FiniteRootSystem r m) (t l u : Fin r → Int)
    (hg : StrictIntersectionGrow F t l u) : (bad F t u).card < (bad F t l).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨fun hl => hi.1 (hg.1 i ⟨hl,hi.2⟩).1,hi.2⟩
  · obtain ⟨i,hi,hj⟩ := hg.2
    intro he
    have hm : i ∈ bad F t l := by
      simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hl => hi ⟨hl,hj.2⟩,hj.2⟩
    rw [← he] at hm
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hm
    exact hm.1 hj.1

lemma assoc_trans {r m : Nat} (F : FiniteRootSystem r m) (l u t : Fin r → Int)
    (h : Associate F l u) (h' : Associate F u t) : Associate F l t :=
  fun i => (h i).trans (h' i)

lemma chains {r m : Nat} (F : FiniteRootSystem r m) (t : Fin r → Int)
    (n : Nat) (l : Fin r → Int) (hn : (bad F t l).card = n) (h : Associate F l t) :
    ∃ tail : List (Fin r → Int),
      (∃ last, (l :: tail).getLast? = some last ∧ SameParabolic F last t) ∧
      (∀ lam ∈ l :: tail, Associate F l lam) ∧
      SomewhatOppositeChain F t (l :: tail) := by
  induction n using Nat.strong_induction_on generalizing l with
  | h n ih =>
    classical
    by_cases hs : SameParabolic F l t
    · exact ⟨[],⟨l,rfl,hs⟩,by simp [Associate],trivial⟩
    obtain ⟨u,ha,ho,hg⟩ := step F l t h hs
    have hut : Associate F u t := fun i => (ha i).symm.trans (h i)
    have hlt := bad_lt F t l u hg
    rw [hn] at hlt
    obtain ⟨tail,hl,hh,hc⟩ := ih _ hlt u rfl hut
    refine ⟨u :: tail,?_,?_,?_⟩
    · simpa using hl
    · intro lam hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact fun i => Iff.rfl
      · exact assoc_trans F l u lam ha (hh lam (by simpa using hm))
    · exact ⟨ho,hg,hc⟩

lemma anychain {r m : Nat} (F : FiniteRootSystem r m) (l : Fin r → Int)
    (xs : List (Fin r → Int)) (last : Fin r → Int)
    (hl : (l :: xs).getLast? = some last) (hc : AnySomewhatOppositeChain F (l :: xs)) :
    Associate F l last := by
  induction xs generalizing l with
  | nil =>
    simp at hl
    subst last
    exact fun i => Iff.rfl
  | cons u xs ih =>
    have h' : SomewhatOpposite F l u ∧ AnySomewhatOppositeChain F (u :: xs) := hc
    exact assoc_trans F l u last h'.1.1 (ih u (by simpa using hl) h'.2)

def F2 : FiniteRootSystem 3 6 where
  root := a2Root
  nonzero := by decide
  negClosed := by decide

def mid2 : Fin 3 → Int := fun k => -a2Borel1 k
def q2 : Fin 3 → Int := fun k => if k = 0 then 0 else 1

lemma notsome2 : ¬ SomewhatOpposite F2 a2Borel1 a2Borel2 := by
  rintro ⟨ha,q,h1,h2,h3⟩
  have h10 := h1 (0 : Fin 6)
  have h14 := h1 (1 : Fin 6)
  have h20 := h2 (3 : Fin 6)
  have h24 := h2 (4 : Fin 6)
  have hq2 := h3 (2 : Fin 6)
  change parabolicSet F2 a2Borel1 0 → 0 ≤ D F2 q 0 at h10
  change parabolicSet F2 a2Borel1 1 → 0 ≤ D F2 q 1 at h14
  change parabolicSet F2 a2Borel2 3 → 0 ≤ D F2 q 3 at h20
  change parabolicSet F2 a2Borel2 4 → 0 ≤ D F2 q 4 at h24
  have a := h10 (by decide)
  have b := h14 (by decide)
  have c := h20 (by decide)
  have d := h24 (by decide)
  have e : D F2 q 2 = 0 := by
    simp [D,intDot,finSumInt,F2,a2Root] at a b c d ⊢
    omega
  have g := (hq2 e).mp ⟨by decide,by decide⟩
  exact (by decide : ¬ leviSet F2 a2Borel1 2) g

end OMA.P_mo_448515

open OMA.P_mo_448515

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_448515.main := by
  refine ⟨?_,?_,?_⟩
  · intro r m F l t h
    refine ⟨warm1 F l t h,warm2 F l t h,?_⟩
    intro q hq i hi
    rw [shared F l i,shared F t i]
    exact h i
  · intro r m F l t h
    obtain ⟨xs,hl,ha,hc⟩ := chains F t _ l rfl h
    exact ⟨l :: xs,rfl,hl,ha,hc⟩
  · refine ⟨F2,rfl,?_,?_,?_,notsome2,mid2,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> decide
    · intro h
      exact (by decide : ¬ parabolicSet F2 a2Borel2 0) ((h 0).mp (by decide))
    · intro h
      exact (by decide : ¬ leviSet F2 a2Borel1 2) ((h.2 2).mp ⟨by decide,by decide⟩)
    · refine ⟨?_,fun _ => 0,?_,?_,?_⟩
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
    · refine ⟨?_,q2,?_,?_,?_⟩
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
    · intro h
      exact (by decide : ¬ leviSet F2 a2Borel1 0) ((h 0).mpr (by decide))
    · intro chain hh hl hc
      cases chain with
      | nil => simp at hh
      | cons l xs =>
        simp at hh
        subst l
        obtain ⟨last,hl,hs⟩ := hl
        have ha := anychain F2 a2Borel1 xs last hl hc
        have h := assoc_trans F2 a2Borel1 last a2MaxParabolic ha (assoc_same F2 last a2MaxParabolic hs)
        exact (by decide : ¬ leviSet F2 a2Borel1 0) ((h 0).mpr (by decide))
