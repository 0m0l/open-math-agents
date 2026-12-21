import OMAStatements.S_mo_394284
import Mathlib

open OMA.S_mo_394284

namespace Bruhat

private theorem fs {n : ℕ} (f : Fin n → ℕ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih _)

private theorem comm {p q : ℕ} (f : Fin p → Fin q → ℕ) :
    finSum (fun i => finSum (f i)) = finSum (fun j => finSum (fun i => f i j)) := by
  simp only [fs]
  exact Finset.sum_comm

private def tr {n : ℕ} (M : ContingencyMatrix n) : ContingencyMatrix n where
  p := M.q
  q := M.p
  entry i j := M.entry j i
  row_pos := M.col_pos
  col_pos := M.row_pos
  total_eq := (comm M.entry).symm.trans M.total_eq

private theorem trCount {n : ℕ} (M : ContingencyMatrix n) :
    stratumCount (tr M) = stratumCount M := by
  funext k
  unfold stratumCount
  split
  · rfl
  · exact (comm (fun i j => if M.entry i j = k then 1 else 0)).symm

private theorem trPoints {n : ℕ} (M : ContingencyMatrix n) :
    numPoints (tr M) = numPoints M :=
  (comm (fun i j => if 0 < M.entry i j then 1 else 0)).symm

private theorem points {n : ℕ} (M : ContingencyMatrix n) :
    numPoints M = ∑ k ∈ Finset.range (n+1), stratumCount M k := by
  have ht := M.total_eq
  simp only [fs] at ht
  have bound (i : Fin M.p) (j : Fin M.q) : M.entry i j < n+1 := by
    apply Nat.lt_succ_of_le
    apply le_trans _ ht.le
    exact le_trans (Finset.single_le_sum (f := M.entry i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun a => ∑ b, M.entry a b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have aux (k : ℕ) : stratumCount M k =
      ∑ i, ∑ j, if M.entry i j = k then (if 0 < k then 1 else 0) else 0 := by
    cases k <;> simp [stratumCount, fs]
  simp only [numPoints, fs, aux]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.mem_range, bound]

private theorem merge {q : ℕ} (c : Fin q) (f : Fin (q+1) → ℕ) (g : Fin q → ℕ)
    (hl : ∀ j : Fin q, j.val < c.val → g j = f j.castSucc)
    (hr : ∀ j : Fin q, c.val < j.val → g j = f j.succ) :
    finSum f + g c = finSum g + (f c.castSucc + f c.succ) := by
  induction q with
  | zero => exact Fin.elim0 c
  | succ q ih =>
    cases c using Fin.cases with
    | zero =>
      have he : (fun i : Fin q => g i.succ) = (fun i => f i.succ.succ) :=
        funext fun i => hr i.succ (Nat.zero_lt_succ _)
      change f 0 + (f (Fin.succ 0) + finSum (fun i : Fin q => f i.succ.succ)) + g 0 =
        g 0 + finSum (fun i : Fin q => g i.succ) + (f 0 + f (Fin.succ 0))
      rw [he]
      omega
    | succ c =>
      have h := ih c (fun j => f j.succ) (fun j => g j.succ)
        (fun j hj => hl j.succ (Nat.succ_lt_succ hj))
        (fun j hj => hr j.succ (Nat.succ_lt_succ hj))
      have h0 : g 0 = f 0 := hl 0 (Nat.zero_lt_succ _)
      change f 0 + finSum (fun j : Fin (q+1) => f j.succ) + g c.succ =
        g 0 + finSum (fun j : Fin q => g j.succ) + (f c.castSucc.succ + f c.succ.succ)
      rw [h0, add_assoc (f 0), h, add_assoc (f 0)]

private def pos (x : ℕ) := if 0 < x then 1 else 0

private theorem loss (a b x y : ℕ)
    (h : x + pos (a+b) = y + (pos a + pos b)) :
    y ≤ x ∧ (y = x → a = 0 ∨ b = 0) := by
  unfold pos at h
  split_ifs at h <;> omega

private theorem horizontal (n : ℕ) (M N : ContingencyMatrix n)
    (hp : M.p = N.p) (hq : M.q = N.q + 1) (c : Fin N.q)
    (step : ∀ (i : Fin M.p) (j : Fin N.q),
      N.entry ⟨i.val, hp ▸ i.isLt⟩ j =
        if j.val < c.val then M.entry i ⟨j.val, by omega⟩
        else if j.val = c.val then M.entry i ⟨c.val, by omega⟩ + M.entry i ⟨c.val + 1, by omega⟩
        else M.entry i ⟨j.val + 1, by omega⟩) :
    (IsAnodyne M N ↔ HorNoCollision M c.val (by omega)) ∧
    (IsAnodyne M N ↔ numPoints M = numPoints N) := by
  have count : IsAnodyne M N → numPoints M = numPoints N := by
    intro h
    unfold IsAnodyne at h
    rw [points, points, h]
  suffices (HorNoCollision M c.val (by omega) → IsAnodyne M N) ∧
      (numPoints M = numPoints N → HorNoCollision M c.val (by omega)) from
    ⟨⟨this.2 ∘ count, this.1⟩, ⟨count, this.1 ∘ this.2⟩⟩
  rcases M with ⟨p, m, f, fr, fc, ft⟩
  rcases N with ⟨u, q, g, gr, gc, gt⟩
  change p = u at hp
  change m = q + 1 at hq
  subst u m
  change Fin q at c
  have row (i : Fin p) (φ : ℕ → ℕ) :
      finSum (fun j => φ (f i j)) + φ (f i c.castSucc + f i c.succ) =
      finSum (fun j => φ (g i j)) + (φ (f i c.castSucc) + φ (f i c.succ)) := by
    have e (j : Fin q) : g i j = if j.val < c.val then f i j.castSucc
        else if j.val = c.val then f i c.castSucc + f i c.succ else f i j.succ := step i j
    have h := merge c (fun j => φ (f i j)) (fun j => φ (g i j))
      (fun j hj => by rw [e, if_pos hj])
      (fun j hj => by rw [e, if_neg (by omega), if_neg (by omega)])
    simpa only [e c, lt_self_iff_false, if_false, if_true] using h
  constructor
  · intro hn
    funext k
    unfold stratumCount
    split
    · rfl
    rename_i hk
    apply congrArg finSum
    funext i
    have h := row i (fun x => if x = k then 1 else 0)
    have z : (0 : ℕ) ≠ k := Ne.symm hk
    have hi : f i c.castSucc = 0 ∨ f i c.succ = 0 := hn i
    rcases hi with hi | hi <;>
      simp only [hi, if_neg z, zero_add, add_zero, add_left_inj] at h <;> exact h
  · intro he
    change finSum (fun i => finSum (fun j => pos (f i j))) =
      finSum (fun i => finSum (fun j => pos (g i j))) at he
    rw [fs, fs (fun i => finSum (fun j => pos (g i j)))] at he
    have h (i : Fin p) := loss _ _ _ _ (row i pos)
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => (h i).1)).mp he.symm
    exact fun i => (h i).2 (eq i (Finset.mem_univ _))

private theorem same {n : ℕ} {M N : ContingencyMatrix n} (h : cmEq M N) : M = N := by
  rcases M with ⟨p,q,f,_,_,_⟩
  rcases N with ⟨u,v,g,_,_,_⟩
  obtain ⟨hp,hq,e⟩ := h
  change p = u at hp
  change q = v at hq
  subst u v
  have : f = g := funext fun i => funext fun j => e i j
  subst g
  rfl

private def key (M : ContingencyMatrix 3) :=
  (M.p, M.q, (List.finRange M.p).map fun i => (List.finRange M.q).map (M.entry i))

private theorem uniqueIndex (i j : Fin stratum21List.length)
    (h : cmEq (stratum21List.get i) (stratum21List.get j)) : i = j := by
  have inj : ∀ a b : Fin stratum21List.length,
      key (stratum21List.get a) = key (stratum21List.get b) → a = b := by decide
  exact inj i j (congrArg key (same h))

private theorem listed {K : ContingencyMatrix 3} (h : K ∈ stratum21List) :
    stratumCount K = stratumCount M1 := by
  simp only [stratum21List, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    funext k
    rcases k with _ | _ | _ | k <;> rfl

private theorem dimensions (M : ContingencyMatrix 3) (h : numPoints M = 2) :
    M.p = 1 ∨ M.p = 2 := by
  have hr := M.row_pos
  simp only [fs] at hr
  have le : M.p ≤ numPoints M := by
    simp only [numPoints, fs]
    calc
      M.p = ∑ _ : Fin M.p, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨j, hj, hj'⟩ := (Finset.sum_pos_iff_of_nonneg
          (fun _ _ => Nat.zero_le _)).mp (hr i)
        exact (show 1 ≤ (if 0 < M.entry i j then 1 else 0 : ℕ) by simp [hj']).trans
          (Finset.single_le_sum (f := fun b => if 0 < M.entry i b then 1 else 0)
            (fun _ _ => Nat.zero_le _) hj)
  have ht := M.total_eq
  simp only [fs] at ht
  obtain ⟨i, _, _⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)).mp (ht.symm ▸ (by decide : 0 < (3 : ℕ)) :
      0 < ∑ i, ∑ j, M.entry i j)
  have hi := i.isLt
  omega

private theorem classify (M : ContingencyMatrix 3) (h : stratumCount M = stratumCount M1) :
    ∃ K ∈ stratum21List, cmEq M K := by
  have hn : numPoints M = 2 := by
    rw [points, h, ← points]
    rfl
  have hp := dimensions M hn
  have hq : M.q = 1 ∨ M.q = 2 := dimensions (tr M) ((trPoints M).trans hn)
  rcases M with ⟨p,q,e,hr,hc,ht⟩
  dsimp only at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · simp [numPoints, finSum] at hn
    split at hn <;> omega
  · have h0 := hc 0
    have h1 := hc 1
    change 0 < e 0 0 + 0 at h0
    change 0 < e 0 1 + 0 at h1
    change e 0 0 + (e 0 1 + 0) + 0 = 3 at ht
    have cases' : (e 0 0 = 2 ∧ e 0 1 = 1) ∨ (e 0 0 = 1 ∧ e 0 1 = 2) := by omega
    rcases cases' with ⟨a,b⟩ | ⟨a,b⟩
    · refine ⟨M4, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i
      fin_cases j <;> assumption
    · refine ⟨M4_swap, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i
      fin_cases j <;> assumption
  · have h0 := hr 0
    have h1 := hr 1
    change 0 < e 0 0 + 0 at h0
    change 0 < e 1 0 + 0 at h1
    change e 0 0 + 0 + (e 1 0 + 0 + 0) = 3 at ht
    have cases' : (e 0 0 = 2 ∧ e 1 0 = 1) ∨ (e 0 0 = 1 ∧ e 1 0 = 2) := by omega
    rcases cases' with ⟨a,b⟩ | ⟨a,b⟩
    · refine ⟨M3, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    · refine ⟨M3_swap, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
  · have r0 := hr 0
    have r1 := hr 1
    have c0 := hc 0
    have c1 := hc 1
    change 0 < e 0 0 + (e 0 1 + 0) at r0
    change 0 < e 1 0 + (e 1 1 + 0) at r1
    change 0 < e 0 0 + (e 1 0 + 0) at c0
    change 0 < e 0 1 + (e 1 1 + 0) at c1
    change e 0 0 + (e 0 1 + 0) + (e 1 0 + (e 1 1 + 0) + 0) = 3 at ht
    change pos (e 0 0) + (pos (e 0 1) + 0) +
      (pos (e 1 0) + (pos (e 1 1) + 0) + 0) = 2 at hn
    have cases' :
        (e 0 0 = 2 ∧ e 0 1 = 0 ∧ e 1 0 = 0 ∧ e 1 1 = 1) ∨
        (e 0 0 = 1 ∧ e 0 1 = 0 ∧ e 1 0 = 0 ∧ e 1 1 = 2) ∨
        (e 0 0 = 0 ∧ e 0 1 = 2 ∧ e 1 0 = 1 ∧ e 1 1 = 0) ∨
        (e 0 0 = 0 ∧ e 0 1 = 1 ∧ e 1 0 = 2 ∧ e 1 1 = 0) := by
      unfold pos at hn
      split_ifs at hn <;> omega
    rcases cases' with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · refine ⟨M1, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    · refine ⟨M1_swap, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    · refine ⟨M1_anti21, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    · refine ⟨M1_anti12, by simp [stratum21List], rfl, rfl, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> assumption

-- The zero space and the one-dimensional space over the field of two elements.
private def H (X Y : Bool) := if X && Y then Bool else Unit

private def val : ∀ {X Y}, H X Y → Bool
  | true, true, f => f
  | false, _, _ => false
  | true, false, _ => false

private def mk : ∀ X Y, Bool → H X Y
  | true, true, b => b
  | false, _, _ => ()
  | true, false, _ => ()

private instance (X Y : Bool) : DecidableEq (H X Y) := by
  cases X <;> cases Y <;> unfold H <;> simp <;> infer_instance

private instance (X Y : Bool) : Fintype (H X Y) := by
  cases X <;> cases Y <;> unfold H <;> simp <;> infer_instance

set_option maxHeartbeats 2000000 in
private def V : PreaddBraidedMonCat where
  Obj := Bool
  Hom := H
  id := fun X => mk X X true
  comp := fun f g => mk _ _ (val f && val g)
  id_comp := by decide
  comp_id := by decide
  comp_assoc := by decide
  zero := fun X Y => mk X Y false
  add := fun f g => mk _ _ (xor (val f) (val g))
  zero_add := by decide
  add_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  comp_zero := by decide
  zero_comp := by decide
  comp_add := by decide
  add_comp := by decide
  unitObj := true
  tensorObj := Bool.and
  tensorHom := fun f g => mk _ _ (val f && val g)
  tensor_id := by decide
  tensor_comp := by decide
  tensor_zero_l := by decide
  tensor_zero_r := by decide
  tensor_add_l := by decide
  tensor_add_r := by decide
  assocHom := fun _ _ _ => mk _ _ true
  assocInv := fun _ _ _ => mk _ _ true
  assoc_hom_inv := by decide
  assoc_inv_hom := by decide
  lunitHom := fun _ => mk _ _ true
  lunitInv := fun _ => mk _ _ true
  lunit_hom_inv := by decide
  lunit_inv_hom := by decide
  runitHom := fun _ => mk _ _ true
  runitInv := fun _ => mk _ _ true
  runit_hom_inv := by decide
  runit_inv_hom := by decide
  braidHom := fun _ _ => mk _ _ true
  braidInv := fun _ _ => mk _ _ true
  braid_hom_inv := by decide
  braid_inv_hom := by decide

private def D (n : Nat) : Bool := decide (n < 2)

private theorem trivialHom {X Y : Bool} (h : X = false ∨ Y = false)
    (f g : V.Hom X Y) : f = g := by
  change H X Y at f g
  cases X <;> cases Y <;> first | rfl | simp at h

private def A : GradedBialgebra V where
  obj := D
  obj_zero := rfl
  mul := fun p q => mk (D p && D q) (D (p + q)) true
  comul := fun p q => mk (D (p + q)) (D p && D q) true
  mul_assoc := by
    intro p q r
    by_cases h : p + q + r < 2
    · have hp : p ≤ 1 := by omega
      have hq : q ≤ 1 := by omega
      have hr : r ≤ 1 := by omega
      interval_cases p <;> interval_cases q <;> interval_cases r <;> rfl
    · exact trivialHom (Or.inr (show D (p + q + r) = false from decide_eq_false h)) _ _
  comul_coassoc := by
    intro p q r
    by_cases h : p + q + r < 2
    · have hp : p ≤ 1 := by omega
      have hq : q ≤ 1 := by omega
      have hr : r ≤ 1 := by omega
      interval_cases p <;> interval_cases q <;> interval_cases r <;> rfl
    · exact trivialHom (Or.inl (show D (p + q + r) = false from decide_eq_false h)) _ _
  mul_unit_l := by
    intro p
    by_cases h : p < 2
    · interval_cases p <;> rfl
    · apply trivialHom
      have e : D p = false := decide_eq_false h
      exact Or.inl (show (D 0 && D p) = false from e)
  mul_unit_r := by intro p; cases h : D p <;> rfl
  comul_counit_l := by
    intro p
    by_cases h : p < 2
    · interval_cases p <;> rfl
    · apply trivialHom
      have e : D p = false := decide_eq_false h
      exact Or.inr (show (D 0 && D p) = false from e)
  comul_counit_r := by intro p; cases h : D p <;> rfl
  bialg_compat := by
    intro p q r s h
    by_cases b : p < 2 ∧ q < 2 ∧ r < 2 ∧ s < 2
    · obtain ⟨hp, hq, hr, hs⟩ := b
      interval_cases p <;> interval_cases q <;> interval_cases r <;>
        interval_cases s <;> first | omega | rfl
    · apply trivialHom
      change (D p && D q) = false ∨ (D r && D s) = false
      simp [D]
      omega

end Bruhat

open Bruhat

theorem OMA.solution : type_of% @OMA.S_mo_394284.main := by
  refine ⟨horizontal, ?_, ?_, ⟨rfl, ?_, uniqueIndex⟩, ?_, V, A, ?_, ?_, ?_, ?_⟩
  · intro n M N hp hq r step
    have h := horizontal n (tr M) (tr N) hq hp r (fun j i => step i j)
    unfold IsAnodyne at h ⊢
    rw [trCount, trCount, trPoints, trPoints] at h
    exact h
  · have h13 : stratumCount M1 = stratumCount M3 :=
      (listed (K := M3) (by simp [stratum21List])).symm
    have h14 : stratumCount M1 = stratumCount M4 :=
      (listed (K := M4) (by simp [stratum21List])).symm
    have h21 : stratumCount M2 ≠ stratumCount M1 := by
      intro h
      exact (by decide : (3 : ℕ) ≠ 1) (congrFun h 1)
    refine ⟨?_, h13, ?_, h14, ?_, fun h => h21 (Eq.trans h h13.symm),
      ?_, fun h => h21 (Eq.trans h h14.symm), h13, h14, h21, rfl, rfl, rfl, rfl⟩
    all_goals exact ⟨rfl, rfl, ⟨0, by decide⟩, by decide⟩
  · intro M
    refine ⟨classify M, ?_⟩
    rintro ⟨K, hK, e⟩
    rw [same e]
    exact listed hK
  · intro W B
    exact ⟨⟨W.id _, W.id_comp _, W.id_comp _⟩,
      ⟨W.id _, W.id_comp _, W.id_comp _⟩,
      ⟨W.braidInv (B.obj 1) (B.obj 2), W.braid_hom_inv _ _, W.braid_inv_hom _ _⟩⟩
  · rintro ⟨g, h, _⟩
    exact Bool.false_ne_true h
  · rintro ⟨g, _, h⟩
    exact Bool.false_ne_true h
  · rintro ⟨f, g, h, _⟩
    exact Bool.false_ne_true h
  · rintro ⟨f, g, _, h⟩
    exact Bool.false_ne_true h
