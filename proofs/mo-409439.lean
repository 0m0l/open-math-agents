import OMAStatements.S_mo_409439
import Mathlib

-- Problem: mo-409439
-- Upstream: https://mathoverflow.net/questions/409439
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_409439
open OMA.S_mo_409439

lemma line {k : Nat} (S : Sub1D k) (f : Fin k × Bool → Int) (hf : IsC0Uncollared S f)
    (w : List (Fin k)) (hn : w ≠ [])
    (hw : ∀ p ∈ adjPairs w, S.adj2 p.1 p.2 = true) :
    f (listLast w hn, true) - f (listHead w hn, false) =
    sumList (w.map (d0Uncollared f)) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => simp [listLast, listHead, sumList, d0Uncollared]
    | cons b w =>
      have h := ih (by simp) (fun p hp => hw p (by rw [adjPairs]; exact List.mem_cons_of_mem _ hp))
      have e := hf a b (hw (a,b) (by simp [adjPairs]))
      rw [listLast, listHead, List.map_cons, sumList, ← h, listHead, d0Uncollared]
      omega

lemma windows {k : Nat} (f : Fin k → Fin k → Int) (g : Fin k → Int)
    (l r : Fin k) (w : List (Fin k)) (hn : w ≠ []) :
    f (listLast w hn) r - f l (listHead w hn) =
      sumList ((collaredTriples l w r).map (fun t => d0Collared f t.1 t.2.1 t.2.2)) ∧
    sumList ((collaredTriples l w r).map (fun t => g t.2.1)) = sumList (w.map g) := by
  unfold collaredTriples
  induction w generalizing l with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => simp [listLast, listHead, adjTriples, sumList, d0Collared]
    | cons b w =>
      obtain ⟨h,e⟩ := ih a (by simp)
      simp only [List.cons_append] at h e ⊢
      rw [listLast, listHead, adjTriples, List.map_cons, sumList, ← h, listHead,
        d0Collared, List.map_cons, sumList, e, List.map_cons, sumList]
      constructor
      · dsimp only; omega
      · rfl

lemma sums {m : Nat} (f : Fin m → Int) :
    sumList ((List.finRange m).map f) = ∑ i, f i := by
  have aux (w : List Int) : sumList w = w.sum := by
    induction w <;> simp_all [sumList]
  rw [aux, ← List.ofFn_eq_map, List.sum_ofFn]

lemma telescope {m : Nat} (hm : 0 < m) (a b : Fin m → Int)
    (h : ∀ i (hi : i + 1 < m), b ⟨i, Nat.lt_of_succ_lt hi⟩ = a ⟨i+1, hi⟩) :
    (∑ i, (b i - a i)) = b ⟨m-1, by omega⟩ - a ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc b, Fin.sum_univ_succ a]
    have e : ∑ i : Fin n, b i.castSucc = ∑ i : Fin n, a i.succ :=
      Finset.sum_congr rfl fun i _ => h i.val (by omega)
    rw [e]
    change _ + b (Fin.last n) - (a 0 + _) = b (Fin.last n) - a 0
    ring

lemma part1 :
    (∀ (k : Nat) (S : Sub1D k),
      (∀ f : Fin k × Bool → Int, IsC0Uncollared S f →
        IsC0Uncollared S (gamma0Uncollared S f) ∧
        d0Uncollared (gamma0Uncollared S f) = gamma1Uncollared S (d0Uncollared f)) ∧
      (∀ (f : Fin k → Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
        d0Collared (gamma0Collared S f) a b c = gamma1Collared S (d0Collared f) a b c) ∧
      (∀ (f : Fin k × Bool → Int), IsC0Uncollared S f →
        (∀ a b c : Fin k, S.adj3 a b c = true →
          d0Collared (forget0 f) a b c = forget1 (d0Uncollared f) a b c) ∧
        (∀ a b : Fin k, S.adj2 a b = true →
          gamma0Collared S (forget0 f) a b = forget0 (gamma0Uncollared S f) a b)) ∧
      (∀ (g : Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
        gamma1Collared S (forget1 g) a b c = forget1 (gamma1Uncollared S g) a b c)) := by
  intro k S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨fun a b h => hf _ _ (S.img_adj2_bdry a b h),
      funext fun a => line S f hf _ (S.img_ne_nil a) (S.img_adj2_int a)⟩
  · intro f a b c _
    exact (windows f (fun _ => 0) (listLast _ (S.img_ne_nil a))
      (listHead _ (S.img_ne_nil c)) _ (S.img_ne_nil b)).1
  · intro f hf
    refine ⟨?_, fun _ _ _ => rfl⟩
    intro a b c h
    simp only [d0Collared, forget0, forget1, d0Uncollared, hf a b (S.adj3_left a b c h)]
  · intro g a b c _
    exact (windows (fun _ _ => 0) g (listLast _ (S.img_ne_nil a))
      (listHead _ (S.img_ne_nil c)) _ (S.img_ne_nil b)).2

lemma part2 :
    ((∀ f : Fin 2 × Bool → Int, IsC0Uncollared thueMorseSub f → d0Uncollared f = fun _ => 0) ∧
     gamma1Uncollared thueMorseSub (fun _ => 1) = (fun _ => 2) ∧
     gamma1Uncollared thueMorseSub (fun i => if i.val = 0 then 1 else -1) = (fun _ => 0) ∧
     (∃ u v : Fin 2 → Fin 2 → Fin 2 → Int,
       (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
         gamma1Collared thueMorseSub u a b c = 2 * u a b c ∧
         gamma1Collared thueMorseSub v a b c = -(v a b c)) ∧
       (∀ (c1 c2 : Int) (f : Fin 2 → Fin 2 → Int),
         (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
           c1 * u a b c + c2 * v a b c = d0Collared f a b c) →
         c1 = 0 ∧ c2 = 0)) ∧
     (∀ f : Fin 2 × Bool → Int, IsC0Uncollared fibonacciSub f → d0Uncollared f = fun _ => 0) ∧
     (∃ inv : (Fin 2 → Int) → (Fin 2 → Int),
       (∀ g : Fin 2 → Int, inv (gamma1Uncollared fibonacciSub g) = g) ∧
       (∀ g : Fin 2 → Int, gamma1Uncollared fibonacciSub (inv g) = g))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    funext a
    exact sub_eq_zero.mpr (hf a a rfl)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · refine ⟨fun _ _ _ => 1, fun a b _ => if a = b then -2 else 1, ?_, ?_⟩
    · decide
    · intro x y f h
      have a := h 0 1 0 rfl
      have b := h 1 0 1 rfl
      have c := h 0 0 1 rfl
      have d := h 1 0 0 rfl
      norm_num [d0Collared] at a b c d
      omega
  · intro f hf
    funext i
    apply sub_eq_zero.mpr
    fin_cases i
    · exact hf 0 0 rfl
    · exact (hf 1 0 rfl).trans ((hf 0 0 rfl).symm.trans (hf 0 1 rfl))
  · refine ⟨fun g i => if i = 0 then g 1 else g 0 - g 1, ?_, ?_⟩
    all_goals
      intro g
      funext i
      fin_cases i <;> norm_num [gamma1Uncollared, fibonacciSub, sumList]

lemma part3 :
    (∀ (p m : Nat) (T : Sub2D p m),
      (∀ f : Fin p → Corner → Int, IsC0_2D T f → IsC1_2D T (d0_2D f)) ∧
      (∀ f : Fin p → Corner → Int, d1_2D (d0_2D f) = fun _ => 0) ∧
      (∀ f : Fin p → Corner → Int, IsC0_2D T f →
        IsC0_2D T (gamma0_2D T f) ∧
        d0_2D (gamma0_2D T f) = gamma1_2D T (d0_2D f)) ∧
      (∀ g : Fin p → Side → Int, IsC1_2D T g →
        IsC1_2D T (gamma1_2D T g) ∧
        d1_2D (gamma1_2D T g) = gamma2_2D T (d1_2D g))) := by
  intro p m T
  let z : Fin m := ⟨0,T.hm⟩
  let u : Fin m := ⟨m-1,Nat.sub_lt T.hm Nat.zero_lt_one⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    constructor
    · intro a b h
      simp only [d0_2D, (hf.1 a b h).1, (hf.1 a b h).2]
    · intro a b h
      simp only [d0_2D, (hf.2 a b h).1, (hf.2 a b h).2]
  · intro f
    funext t
    simp only [d1_2D, d0_2D]
    ring
  · intro f hf
    constructor
    · exact ⟨fun a b h => ⟨(hf.1 _ _ (T.grid_adjH_bdry a b h z)).1,
          (hf.1 _ _ (T.grid_adjH_bdry a b h u)).2⟩,
        fun a b h => ⟨(hf.2 _ _ (T.grid_adjV_bdry a b h z)).1,
          (hf.2 _ _ (T.grid_adjV_bdry a b h u)).2⟩⟩
    · funext t s
      cases s <;> simp only [d0_2D, gamma0_2D, gamma1_2D, sums] <;>
        symm <;> apply telescope T.hm
      · exact fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi z)).1
      · exact fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi u)).2
      · exact fun j hj => (hf.2 _ _ (T.grid_adjV_int t z j hj)).1
      · exact fun j hj => (hf.2 _ _ (T.grid_adjV_int t u j hj)).2
  · intro g hg
    constructor
    · constructor <;> intro a b h <;> simp only [gamma1_2D, sums] <;>
        apply Finset.sum_congr rfl
      · exact fun j _ => hg.1 _ _ (T.grid_adjH_bdry a b h j)
      · exact fun i _ => hg.2 _ _ (T.grid_adjV_bdry a b h i)
    · funext t
      have hor (j : Fin m) := telescope T.hm
        (fun i => g (T.grid t i j) Side.W) (fun i => g (T.grid t i j) Side.E)
        (fun i hi => hg.1 _ _ (T.grid_adjH_int t i hi j))
      have ver (i : Fin m) := telescope T.hm
        (fun j => g (T.grid t i j) Side.S) (fun j => g (T.grid t i j) Side.N)
        (fun j hj => hg.2 _ _ (T.grid_adjV_int t i j hj))
      have diff (a : Fin p) : d1_2D g a =
          (g a Side.E - g a Side.W) - (g a Side.N - g a Side.S) := by
        unfold d1_2D
        ring
      simp only [gamma2_2D, sums, diff, Finset.sum_sub_distrib] at *
      have H := congrArg (fun F : Fin m → Int => ∑ j, F j) (funext hor)
      have V := congrArg (fun F : Fin m → Int => ∑ i, F i) (funext ver)
      simp only [Finset.sum_sub_distrib] at H V
      rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => g (T.grid t i j) Side.W)] at H
      simp only [d1_2D, gamma1_2D, sums]
      rw [H, V]
      ring

lemma part4 :
    ((∀ f : Fin 4 → Corner → Int, IsC0_2D tm2D f → d0_2D f = fun _ _ => 0) ∧
     (∀ g : Fin 4 → Side → Int, IsC1_2D tm2D g → d1_2D g = fun _ => 0) ∧
     gamma2_2D tm2D (fun _ => 1) = (fun _ => 4) ∧
     (∃ f : Fin 9 → Corner → Int, IsC0_2D bip2D f ∧ ∃ t : Fin 9, ∃ s : Side, d0_2D f t s ≠ 0) ∧
     (∃ g : Fin 9 → Side → Int, IsC1_2D bip2D g ∧ ∃ t : Fin 9, d1_2D g t ≠ 0) ∧
     gamma2_2D bip2D (fun _ => 1) = (fun _ => 4) ∧
     (∀ (c : Int), c ≠ 0 → ∀ g : Fin 9 → Side → Int, IsC1_2D bip2D g → d1_2D g ≠ fun _ => c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    funext t s
    have H := hf.1 t t (by simp [tm2D])
    have V := hf.2 t t (by simp [tm2D])
    cases s <;> simp only [d0_2D] <;> omega
  · intro g hg
    funext t
    have H := hg.1 t t (by simp [tm2D])
    have V := hg.2 t t (by simp [tm2D])
    simp only [d1_2D, H, V]
    ring
  · funext t
    rfl
  · refine ⟨fun t c => match c with
        | Corner.SW | Corner.NW => if t.val / 3 = 0 then 0 else 1
        | Corner.SE | Corner.NE => if t.val / 3 = 0 then 1 else 0,
        ?_, 0, Side.S, ?_⟩
    · unfold IsC0_2D
      decide
    · decide
  · refine ⟨fun t s => match s with
        | Side.W => if t.val / 3 = 0 then 0 else 1
        | Side.E => if t.val / 3 = 0 then 1 else 0
        | _ => 0, ?_, 0, ?_⟩
    · unfold IsC1_2D
      decide
    · decide
  · funext t
    rfl
  · intro c hc g hg e
    have a := congrFun e 0
    have b := congrFun e 1
    have d := congrFun e 3
    have f := congrFun e 4
    simp only [d1_2D] at a b d f
    have h₁ := hg.1 0 3 rfl
    have h₂ := hg.1 3 0 rfl
    have h₃ := hg.1 1 4 rfl
    have h₄ := hg.1 4 1 rfl
    have v₁ := hg.2 0 1 rfl
    have v₂ := hg.2 1 0 rfl
    have v₃ := hg.2 3 4 rfl
    have v₄ := hg.2 4 3 rfl
    omega

end OMA.Aux_mo_409439

theorem OMA.solution : type_of% @OMA.S_mo_409439.main := by
  exact ⟨OMA.Aux_mo_409439.part1, OMA.Aux_mo_409439.part2,
    OMA.Aux_mo_409439.part3, OMA.Aux_mo_409439.part4⟩
