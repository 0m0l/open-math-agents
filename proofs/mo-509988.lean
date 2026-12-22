import OMAStatements.S_mo_509988

open Function

namespace MoAux
open OMA.S_mo_509988

variable {X : Type} (r : X × X ≃ X × X)

def stepL (b : Bool) : ℕ → List X → List X
  | 0, x :: y :: t => (if b then r (x, y) else r.symm (x, y)).1 ::
      (if b then r (x, y) else r.symm (x, y)).2 :: t
  | i+1, x :: t => x :: stepL b i t
  | _, l => l

def actL (w : List (ℕ × Bool)) (l : List X) : List X := w.foldr (fun g l => stepL r g.2 g.1 l) l

def push (c : X) : List X → X × List X
  | [] => (c, [])
  | a :: t => ((r (a, (push c t).1)).1, (r (a, (push c t).1)).2 :: (push c t).2)

def pushW : List X → List X → List X × List X
  | [], l => ([], l)
  | c :: U, l => ((push r c l).1 :: (pushW U (push r c l).2).1, (pushW U (push r c l).2).2)

def gs : List X → X → X
  | [], a => a
  | b :: t, a => gs t (r (a, b)).2

def J : List X → List X
  | [] => []
  | a :: t => gs r t a :: J t

lemma ybe' (hr : IsYBE r) (a b c : X) :
    (r (a, (r (b, c)).1)).1 = (r ((r (a, b)).1, (r ((r (a, b)).2, c)).1)).1 ∧
    (r ((r (a, (r (b, c)).1)).2, (r (b, c)).2)).1 = (r ((r (a, b)).1, (r ((r (a, b)).2, c)).1)).2 ∧
    (r ((r (a, (r (b, c)).1)).2, (r (b, c)).2)).2 = (r ((r (a, b)).2, c)).2 := by
  have h := hr a b c
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

lemma stepL_tf (i : ℕ) (l : List X) : stepL r true i (stepL r false i l) = l := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t => simp [stepL]
  | succ i ih =>
    match l with
    | [] => rfl
    | a :: t => simp [stepL, ih]

lemma stepL_ft (i : ℕ) (l : List X) : stepL r false i (stepL r true i l) = l := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t => simp [stepL]
  | succ i ih =>
    match l with
    | [] => rfl
    | a :: t => simp [stepL, ih]

lemma length_stepL (b : Bool) (i : ℕ) (l : List X) : (stepL r b i l).length = l.length := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t => simp [stepL]
  | succ i ih =>
    match l with
    | [] => rfl
    | a :: t => simp [stepL, ih]

lemma push_step_true (hr : IsYBE r) (c : X) (i : ℕ) (l : List X) :
    push r c (stepL r true i l) = ((push r c l).1, stepL r true i (push r c l).2) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t =>
      obtain ⟨h1, h2, h3⟩ := ybe' r hr a b (push r c t).1
      simp only [stepL, push, if_true]
      rw [h1, h2, h3]
  | succ i ih =>
    match l with
    | [] => rfl
    | a :: t => simp [stepL, push, ih]

lemma push_step (hr : IsYBE r) (c : X) (b : Bool) (i : ℕ) (l : List X) :
    push r c (stepL r b i l) = ((push r c l).1, stepL r b i (push r c l).2) := by
  cases b with
  | true => exact push_step_true r hr c i l
  | false =>
    have := push_step_true r hr c i (stepL r false i l)
    rw [stepL_tf] at this
    rw [this, stepL_ft]


lemma pushW_step (hr : IsYBE r) (U : List X) (b : Bool) (i : ℕ) (l : List X) :
    pushW r U (stepL r b i l) = ((pushW r U l).1, stepL r b i (pushW r U l).2) := by
  induction U generalizing l with
  | nil => rfl
  | cons c U ih => simp [pushW, push_step r hr, ih]

lemma pushW_act (hr : IsYBE r) (U : List X) (w : List (ℕ × Bool)) (l : List X) :
    pushW r U (actL r w l) = ((pushW r U l).1, actL r w (pushW r U l).2) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [actL, List.foldr_cons] at ih ⊢
    rw [pushW_step r hr, ih]

lemma push_inj2 (c c' : X) (l l' : List X) (h : push r c l = push r c' l') : c = c' ∧ l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp [push] at h; exact ⟨h, rfl⟩
    | cons a t => simp [push] at h
  | cons a t ih =>
    cases l' with
    | nil => simp [push] at h
    | cons a' t' =>
      simp only [push, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have h4 : r (a, (push r c t).1) = r (a', (push r c' t').1) := Prod.ext h1 h2
      have h5 := r.injective h4
      simp only [Prod.mk.injEq] at h5
      obtain ⟨h6, h7⟩ := ih t' (Prod.ext h5.2 h3)
      exact ⟨h6, by rw [h5.1, h7]⟩

lemma pushW_inj2 (U U' l l' : List X) (h : pushW r U l = pushW r U' l') : U = U' ∧ l = l' := by
  induction U generalizing U' l l' with
  | nil =>
    cases U' with
    | nil => simp [pushW] at h; exact ⟨rfl, h⟩
    | cons c U' => simp [pushW] at h
  | cons c U ih =>
    cases U' with
    | nil => simp [pushW] at h
    | cons c' U' =>
      simp only [pushW, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨h4, h5⟩ := ih U' _ _ (Prod.ext h2 h3)
      obtain ⟨h6, h7⟩ := push_inj2 r c c' l l' (Prod.ext h1 h5)
      exact ⟨by rw [h6, h4], h7⟩

lemma length_push (c : X) (l : List X) : (push r c l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [push, ih]

lemma length_pushW1 (U l : List X) : (pushW r U l).1.length = U.length := by
  induction U generalizing l with
  | nil => rfl
  | cons c U ih => simp [pushW, ih]

lemma length_pushW2 (U l : List X) : (pushW r U l).2.length = l.length := by
  induction U generalizing l with
  | nil => rfl
  | cons c U ih => simp [pushW, ih, length_push]

lemma gs_append (U V : List X) (a : X) : gs r (U ++ V) a = gs r V (gs r U a) := by
  induction U generalizing a with
  | nil => rfl
  | cons b U ih => simp [gs, ih]

lemma gs_step_true (hr : IsYBE r) (i : ℕ) (l : List X) : gs r (stepL r true i l) = gs r l := by
  funext a
  induction i generalizing l a with
  | zero =>
    match l with
    | [] => rfl
    | [x] => rfl
    | x :: y :: t =>
      obtain ⟨_, _, h3⟩ := ybe' r hr a x y
      simp only [stepL, gs, if_true]
      rw [h3]
  | succ i ih =>
    match l with
    | [] => rfl
    | x :: t => simp [stepL, gs, ih]

lemma gs_step (hr : IsYBE r) (b : Bool) (i : ℕ) (l : List X) : gs r (stepL r b i l) = gs r l := by
  cases b with
  | true => exact gs_step_true r hr i l
  | false =>
    have := gs_step_true r hr i (stepL r false i l)
    rw [stepL_tf] at this
    exact this.symm

lemma pushW_append (U V l : List X) :
    pushW r (U ++ V) l = ((pushW r U l).1 ++ (pushW r V (pushW r U l).2).1,
      (pushW r V (pushW r U l).2).2) := by
  induction U generalizing l with
  | nil => rfl
  | cons c U ih => simp [pushW, ih]

lemma pushW_cons (U : List X) (a : X) (t : List X) :
    (pushW r U (a :: t)).2 = gs r (pushW r U t).1 a :: (pushW r U t).2 := by
  induction U generalizing a t with
  | nil => rfl
  | cons c U ih => simp [pushW, push, ih, gs]

lemma gs_push (hr : IsYBE r) (c : X) (t : List X) (a : X) :
    gs r (push r c t).2 (r (a, (push r c t).1)).2 = (r (gs r t a, c)).2 := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨_, _, h3⟩ := ybe' r hr a b (push r c t).1
    simp only [push, gs]
    rw [h3, ih]

lemma J_push (hr : IsYBE r) (c : X) (t : List X) :
    J r (push r c t).2 = (J r t).map (fun x => (r (x, c)).2) := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    simp only [push, J, List.map_cons]
    rw [gs_push r hr, ih]

lemma gs_pushW (hr : IsYBE r) (U l : List X) (a : X) :
    gs r (pushW r U l).2 (gs r (pushW r U l).1 a) = gs r U (gs r l a) := by
  induction U generalizing l a with
  | nil => rfl
  | cons c U ih =>
    simp only [pushW, gs]
    rw [ih, gs_push r hr]

lemma J_pushW (hr : IsYBE r) (U l : List X) :
    J r (pushW r U l).2 = (J r l).map (gs r U) := by
  induction U generalizing l with
  | nil => simp [pushW, gs]
  | cons c U ih =>
    simp only [pushW]
    rw [ih, J_push r hr, List.map_map]
    rfl


lemma nat_pow_ineq (D c : ℕ) (hD1 : 1 ≤ D) : ∃ q : ℕ, (D - 1) ^ q * c < D ^ q := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0:ℝ) < D := by linarith
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / ((c:ℝ) + 1) by positivity)
    (show ((D:ℝ) - 1) / D < 1 by rw [div_lt_one hD0]; linarith)
  refine ⟨q, ?_⟩
  have hc : ((D - 1 : ℕ) : ℝ) = (D:ℝ) - 1 := by rw [Nat.cast_sub hD1]; simp
  suffices h : ((D - 1 : ℕ) : ℝ) ^ q * (c:ℝ) < (D:ℝ) ^ q by exact_mod_cast h
  rw [hc]
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hq
  have h0 : (0:ℝ) ≤ ((D:ℝ) - 1) ^ q := pow_nonneg (by linarith) q
  nlinarith

lemma gs_nil : gs r ([] : List X) = id := by funext a; rfl

section Fin
variable [Finite X]

noncomputable def kk : ℕ := sInf {m | ∃ U : List X, (Set.range (gs r U)).ncard = m}

lemma kk_le (U : List X) : kk r ≤ (Set.range (gs r U)).ncard := Nat.sInf_le ⟨U, rfl⟩

lemma kk_attained : ∃ U : List X, (Set.range (gs r U)).ncard = kk r :=
  Nat.sInf_mem (s := {m | ∃ U : List X, (Set.range (gs r U)).ncard = m}) ⟨_, [], rfl⟩

lemma range_gs_append (U V : List X) : Set.range (gs r (U ++ V)) = gs r V '' Set.range (gs r U) := by
  rw [← Set.range_comp]
  congr 1
  funext a
  exact gs_append r U V a

lemma injOn_of_rank (P Q : List X) (hP : (Set.range (gs r P)).ncard = kk r) :
    Set.InjOn (gs r Q) (Set.range (gs r P)) := by
  apply Set.injOn_of_ncard_image_eq _ (Set.toFinite _)
  apply le_antisymm (Set.ncard_image_le (Set.toFinite _))
  rw [hP, ← range_gs_append]
  exact kk_le r _

lemma rank_append_le_right (U V : List X) :
    (Set.range (gs r (U ++ V))).ncard ≤ (Set.range (gs r V)).ncard := by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rw [range_gs_append]
  exact Set.image_subset_range _ _

lemma rank_append_le_left (U V : List X) :
    (Set.range (gs r (U ++ V))).ncard ≤ (Set.range (gs r U)).ncard := by
  rw [range_gs_append]
  exact Set.ncard_image_le (Set.toFinite _)

end Fin

section Count

def allW [Fintype X] [DecidableEq X] (n : ℕ) : Finset (List X) :=
  (Finset.univ : Finset (List.Vector X n)).image List.Vector.toList

lemma mem_allW [Fintype X] [DecidableEq X] (n : ℕ) (l : List X) : l ∈ allW n ↔ l.length = n := by
  rw [allW, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩; exact v.toList_length
  · intro h; exact ⟨⟨l, h⟩, rfl⟩

lemma card_allW [Fintype X] [DecidableEq X] (n : ℕ) : (allW (X := X) n).card ≤ Fintype.card X ^ n := by
  exact (Finset.card_image_le (s := (Finset.univ : Finset (List.Vector X n)))).trans
    (le_of_eq (by rw [Finset.card_univ, card_vector]))

def badS [Fintype X] [DecidableEq X] (L : ℕ) (U0 : List X) : ℕ → Finset (List X)
  | 0 => {[]}
  | q + 1 => ((allW L).erase U0).biUnion (fun B => (badS L U0 q).image (fun w => B ++ w))

lemma card_badS [Fintype X] [DecidableEq X] (U0 : List X) (q : ℕ) :
    (badS U0.length U0 q).card ≤ ((allW (X := X) U0.length).card - 1) ^ q := by
  induction q with
  | zero => simp [badS]
  | succ q ih =>
    simp only [badS]
    refine (Finset.card_biUnion_le_card_mul _ _ (((allW (X := X) U0.length).card - 1) ^ q) ?_).trans ?_
    · intro B _
      exact Finset.card_image_le.trans ih
    · rw [Finset.card_erase_of_mem ((mem_allW _ _).2 rfl), pow_succ]
      rw [mul_comm]

lemma mem_badS [Finite X] [Fintype X] [DecidableEq X] (U0 : List X)
    (hU0 : (Set.range (gs r U0)).ncard = kk r) :
    ∀ (q : ℕ) (O : List X), O.length = U0.length * q → kk r < (Set.range (gs r O)).ncard →
      O ∈ badS U0.length U0 q := by
  intro q
  induction q with
  | zero =>
    intro O hO _
    simp at hO
    simp [badS, hO]
  | succ q ih =>
    intro O hO hk
    have hsplit := List.take_append_drop U0.length O
    have hB : (O.take U0.length).length = U0.length := by
      rw [List.length_take]; rw [hO]; apply min_eq_left; nlinarith
    have hD : (O.drop U0.length).length = U0.length * q := by
      rw [List.length_drop, hO]; rw [Nat.mul_succ]; omega
    have hk2 : kk r < (Set.range (gs r (O.drop U0.length))).ncard := by
      refine lt_of_lt_of_le hk ?_
      conv_lhs => rw [← hsplit]
      exact rank_append_le_right r _ _
    have hne : O.take U0.length ≠ U0 := by
      intro heq
      have := rank_append_le_left r (O.take U0.length) (O.drop U0.length)
      rw [hsplit, heq, hU0] at this
      omega
    simp only [badS, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image]
    exact ⟨O.take U0.length, ⟨hne, (mem_allW _ _).2 hB⟩, O.drop U0.length, ih _ hD hk2, hsplit⟩

lemma exists_good [Finite X] (s : List X) :
    ∃ V : List X, (Set.range (gs r (pushW r V s).1)).ncard = kk r := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨U0, hU0⟩ := kk_attained r
  by_contra hcon
  push Not at hcon
  have hgt : ∀ V : List X, kk r < (Set.range (gs r (pushW r V s).1)).ncard :=
    fun V => lt_of_le_of_ne (kk_le r _) (Ne.symm (hcon V))
  have hmem : U0 ∈ allW (X := X) U0.length := (mem_allW _ _).2 rfl
  have hD1 : 1 ≤ (allW (X := X) U0.length).card := Finset.card_pos.2 ⟨_, hmem⟩
  obtain ⟨q, hq⟩ := nat_pow_ineq (allW (X := X) U0.length).card (Fintype.card X ^ s.length) hD1
  have hinj := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (List.Vector X (U0.length * q))))
    (t := badS U0.length U0 q ×ˢ allW s.length) (fun V => pushW r V.toList s)
    (by
      intro V _
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      refine ⟨mem_badS r U0 hU0 q _ ?_ (hgt V.toList), (mem_allW _ _).2 (length_pushW2 r _ _)⟩
      rw [length_pushW1]; exact V.toList_length)
    (by
      intro V _ V' _ h
      exact List.Vector.eq _ _ (pushW_inj2 r _ _ _ _ h).1)
  rw [Finset.card_univ, card_vector, Finset.card_product] at hinj
  have h1 := card_badS U0 q
  have h2 := card_allW (X := X) s.length
  have h3 := card_allW (X := X) U0.length
  have h4 : (allW (X := X) U0.length).card ^ q ≤ Fintype.card X ^ (U0.length * q) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h3 q
  have h5 : (badS U0.length U0 q).card * (allW (X := X) s.length).card ≤
      ((allW (X := X) U0.length).card - 1) ^ q * Fintype.card X ^ s.length :=
    Nat.mul_le_mul h1 h2
  omega

end Count

section Main
variable [Finite X]

lemma mergeL (hr : IsYBE r) (p : List X) : ∀ p' : List X, p.length = p'.length → J r p = J r p' →
    ∃ V : List X, (pushW r V p).2 = (pushW r V p').2 := by
  induction p with
  | nil =>
    intro p' hl _
    cases p' with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hl
  | cons a t ih =>
    intro p' hl hJ
    cases p' with
    | nil => simp at hl
    | cons a' t' =>
      simp only [J, List.cons.injEq] at hJ
      obtain ⟨hJ1, hJ2⟩ := hJ
      obtain ⟨V1, hV1⟩ := ih t' (by simpa using hl) hJ2
      have e1 := pushW_cons r V1 a t
      have e2 := pushW_cons r V1 a' t'
      rw [← hV1] at e2
      have hJ3 : J r (pushW r V1 (a :: t)).2 = J r (pushW r V1 (a' :: t')).2 := by
        rw [J_pushW r hr, J_pushW r hr]; simp [J, hJ1, hJ2]
      rw [e1, e2] at hJ3
      simp only [J, List.cons.injEq] at hJ3
      obtain ⟨V2, hV2⟩ := exists_good r (pushW r V1 t).2
      have key := gs_pushW r hr V2 (pushW r V1 t).2
      have hinj := injOn_of_rank r (pushW r V2 (pushW r V1 t).2).1 (pushW r V2 (pushW r V1 t).2).2 hV2
      have hm : gs r (pushW r V2 (pushW r V1 t).2).1 (gs r (pushW r V1 t).1 a) =
          gs r (pushW r V2 (pushW r V1 t).2).1 (gs r (pushW r V1 t').1 a') := by
        apply hinj (Set.mem_range_self _) (Set.mem_range_self _)
        rw [key, key, hJ3.1]
      refine ⟨V1 ++ V2, ?_⟩
      rw [pushW_append, pushW_append]
      simp only
      rw [e1, e2, pushW_cons, pushW_cons, hm]

lemma map_eq_of_injOn {f : X → X} {S : Set X} (hf : Set.InjOn f S) :
    ∀ l1 l2 : List X, (∀ x ∈ l1, x ∈ S) → (∀ x ∈ l2, x ∈ S) → l1.map f = l2.map f → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ h; cases l2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => simp at h
    | cons b u =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hab := hf (h1 a (by simp)) (h2 b (by simp)) h.1
      rw [hab, ih u (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h.2]

noncomputable def U0 : List X := Classical.choose (kk_attained r)

lemma U0_spec : (Set.range (gs r (U0 r))).ncard = kk r := Classical.choose_spec (kk_attained r)

lemma PC (hr : IsYBE r) (x x' : List X) (hl : x.length = x'.length)
    (h : (J r x).map (gs r (U0 r)) = (J r x').map (gs r (U0 r))) (b : Bool) (i : ℕ) :
    (J r (stepL r b i x)).map (gs r (U0 r)) = (J r (stepL r b i x')).map (gs r (U0 r)) := by
  have hz : J r (pushW r (U0 r) x).2 = J r (pushW r (U0 r) x').2 := by
    rw [J_pushW r hr, J_pushW r hr, h]
  obtain ⟨V, hV⟩ := mergeL r hr _ _ (by rw [length_pushW2, length_pushW2, hl]) hz
  have h1 : ∀ y : List X, J r (stepL r b i (pushW r V (pushW r (U0 r) y).2).2) =
      ((J r (stepL r b i y)).map (gs r (U0 r))).map (gs r V) := by
    intro y
    have a1 := congrArg Prod.snd (pushW_step r hr V b i (pushW r (U0 r) y).2)
    have a2 := congrArg Prod.snd (pushW_step r hr (U0 r) b i y)
    simp only at a1 a2
    rw [← a1, J_pushW r hr, ← a2, J_pushW r hr]
  have h2 := h1 x
  rw [hV, h1 x'] at h2
  have hinj := injOn_of_rank r (U0 r) V (U0_spec r)
  refine map_eq_of_injOn hinj _ _ ?_ ?_ h2.symm
  · intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; exact Set.mem_range_self _
  · intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; exact Set.mem_range_self _

end Main

def rstep {Z : Type} (op : Z → Z → Z) : ℕ → List Z → List Z
  | 0, x :: y :: t => op x y :: x :: t
  | i+1, x :: t => x :: rstep op i t
  | _, l => l

lemma stepL_rackR {Z : Type} (op : Z → Z → Z) (h : ∀ a, Function.Bijective (op a)) (i : ℕ)
    (m : List Z) : stepL (rackR op h) true i m = rstep op i m := by
  induction i generalizing m with
  | zero =>
    match m with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t => simp only [stepL, rstep, if_true]; rfl
  | succ i ih =>
    match m with
    | [] => rfl
    | a :: t => simp [stepL, rstep, ih]

lemma length_J (l : List X) : (J r l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [J, ih]

lemma J_two (a b : X) : J r [a, b] = [(r (a, b)).2, b] := rfl

lemma J_step_two (a b : X) : J r (stepL r true 0 [a, b]) = [(r (r (a, b))).2, (r (a, b)).2] := by
  simp [stepL, J, gs]

lemma length_actL (w : List (ℕ × Bool)) (l : List X) : (actL r w l).length = l.length := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [actL, List.foldr_cons] at ih ⊢
    rw [length_stepL, ih]

lemma ofFn_step (i : ℕ) (b : Bool) : ∀ (n : ℕ) (x : Fin n → X),
    List.ofFn (step r n (i, b) x) = stepL r b i (List.ofFn x) := by
  induction i with
  | zero =>
    intro n x
    match n with
    | 0 => simp [step, stepL]
    | 1 => simp [step, stepL]
    | n + 2 =>
      simp only [List.ofFn_succ, stepL]
      unfold step
      rw [dif_pos (by omega)]
      simp only [List.cons.injEq]
      refine ⟨?_, ?_, ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · congr 1
  | succ i ih =>
    intro n x
    match n with
    | 0 => simp [step, stepL]
    | n + 1 =>
      rw [List.ofFn_succ, List.ofFn_succ, stepL, ← ih]
      congr 1
      · unfold step
        split_ifs <;> simp [Function.update_apply, Fin.ext_iff]
      · congr 1
        funext j
        unfold step
        split_ifs <;> simp_all [Function.update_apply, Fin.ext_iff] <;> omega

lemma ofFn_act (n : ℕ) (w : List (ℕ × Bool)) (x : Fin n → X) :
    List.ofFn (act r n w x) = actL r w (List.ofFn x) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [act, actL, List.foldr_cons] at ih ⊢
    rw [ofFn_step, ih]

section Rack
variable [Finite X]

lemma range_eq (P : List X) : Set.range (gs r (P ++ U0 r)) = Set.range (gs r (U0 r)) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rw [range_gs_append]; exact Set.image_subset_range _ _
  · rw [U0_spec]; exact kk_le r _

abbrev Y := ↥(Set.range (gs r (U0 r)))

noncomputable def eY (x : X) : Y r := ⟨gs r (U0 r) x, Set.mem_range_self x⟩

noncomputable def psi (l : List X) : List (Y r) := (J r l).map (eY r)

lemma length_psi (l : List X) : (psi r l).length = l.length := by
  simp [psi, length_J]

lemma psi_eq_iff (l l' : List X) :
    psi r l = psi r l' ↔ (J r l).map (gs r (U0 r)) = (J r l').map (gs r (U0 r)) := by
  constructor
  · intro h
    have := congrArg (List.map Subtype.val) h
    simp only [psi, List.map_map] at this
    exact this
  · intro h
    apply List.map_injective_iff.2 Subtype.val_injective
    simp only [psi, List.map_map]
    exact h

lemma exists_rep (u v : Y r) : ∃ a b : X, eY r (r (a, b)).2 = u ∧ eY r b = v := by
  obtain ⟨b, hb⟩ := v.2
  have hu : u.1 ∈ Set.range (gs r ([b] ++ U0 r)) := by rw [range_eq]; exact u.2
  obtain ⟨a, ha⟩ := hu
  refine ⟨a, b, ?_, Subtype.ext hb⟩
  apply Subtype.ext
  rw [← ha, gs_append]
  rfl

noncomputable def opY (u v : Y r) : Y r :=
  eY r (r (r ((Classical.choose (exists_rep r u v)),
    (Classical.choose (Classical.choose_spec (exists_rep r u v)))))).2

lemma op_lemma (hr : IsYBE r) (s : List X) (a b : X) :
    eY r (gs r s (r (r (a, b))).2) = opY r (eY r (gs r s (r (a, b)).2)) (eY r (gs r s b)) := by
  set u := eY r (gs r s (r (a, b)).2)
  set v := eY r (gs r s b)
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_rep r u v))
  set a0 := Classical.choose (exists_rep r u v)
  set b0 := Classical.choose (Classical.choose_spec (exists_rep r u v))
  have hop : opY r u v = eY r (r (r (a0, b0))).2 := rfl
  rw [hop]
  set y := (pushW r s [a, b]).2
  have hJy : J r y = [gs r s (r (a, b)).2, gs r s b] := by
    simp only [y]; rw [J_pushW r hr, J_two]; rfl
  have hstep : J r (stepL r true 0 y) = [gs r s (r (r (a, b))).2, gs r s (r (a, b)).2] := by
    have a1 := congrArg Prod.snd (pushW_step r hr s true 0 [a, b])
    simp only at a1
    simp only [y]; rw [← a1, J_pushW r hr, J_step_two]; rfl
  have hpc := PC r hr [a0, b0] y (by simp [y, length_pushW2]) (by
    rw [J_two, hJy]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨congrArg Subtype.val (hspec.1.trans rfl), congrArg Subtype.val hspec.2⟩) true 0
  rw [J_step_two, hstep] at hpc
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpc
  apply Subtype.ext
  exact hpc.1.symm

lemma psi_step_true (hr : IsYBE r) (i : ℕ) (l : List X) :
    psi r (stepL r true i l) = rstep (opY r) i (psi r l) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [a] => rfl
    | a :: b :: t =>
      simp only [stepL, if_true, psi, J, gs, List.map_cons, rstep]
      rw [Prod.mk.eta, op_lemma r hr t a b]
  | succ i ih =>
    match l with
    | [] => rfl
    | a :: t =>
      have := ih t
      simp only [psi] at this
      simp only [stepL, psi, J, List.map_cons, rstep]
      rw [gs_step r hr, this]

lemma psi_surj : ∀ m : List (Y r), ∃ l : List X, psi r l = m := by
  intro m
  induction m with
  | nil => exact ⟨[], rfl⟩
  | cons u m ih =>
    obtain ⟨l, hl⟩ := ih
    have hu : u.1 ∈ Set.range (gs r (l ++ U0 r)) := by rw [range_eq]; exact u.2
    obtain ⟨a, ha⟩ := hu
    refine ⟨a :: l, ?_⟩
    simp only [psi, J, List.map_cons]
    simp only [psi] at hl
    rw [hl]
    congr 1
    apply Subtype.ext
    rw [← ha, gs_append]
    rfl

lemma opY_bij (hr : IsYBE r) : ∀ u : Y r, Function.Bijective (opY r u) := by
  intro u
  have hs : Function.Surjective (opY r u) := by
    intro p
    obtain ⟨l, hl⟩ := psi_surj r [p, u]
    have h1 : psi r (stepL r true 0 (stepL r false 0 l)) = psi r l := by rw [stepL_tf]
    rw [psi_step_true r hr] at h1
    have hlen : (psi r (stepL r false 0 l)).length = 2 := by
      rw [length_psi, length_stepL, ← length_psi, hl]; rfl
    obtain ⟨a', b', hab⟩ := List.length_eq_two.1 hlen
    rw [hab, hl] at h1
    simp only [rstep, List.cons.injEq] at h1
    exact ⟨b', by rw [← h1.2.1]; exact h1.1⟩
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

lemma ybe_list (hr : IsYBE r) (a b c : X) :
    stepL r true 1 (stepL r true 0 (stepL r true 1 [a, b, c])) =
      stepL r true 0 (stepL r true 1 (stepL r true 0 [a, b, c])) := by
  have h := hr a b c
  simp only [Prod.mk.injEq] at h
  simp only [stepL, if_true, List.cons.injEq]
  exact ⟨h.1, h.2.1, h.2.2, trivial⟩

lemma opY_LD (hr : IsYBE r) (u v w : Y r) :
    opY r u (opY r v w) = opY r (opY r u v) (opY r u w) := by
  obtain ⟨l, hl⟩ := psi_surj r [u, v, w]
  have hlen : l.length = 3 := by rw [← length_psi r, hl]; rfl
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
  have h := congrArg (psi r) (ybe_list r hr a b c)
  simp only [psi_step_true r hr] at h
  rw [hl] at h
  simp only [rstep, List.cons.injEq] at h
  exact h.1

lemma psi_step (hr : IsYBE r) (b : Bool) (i : ℕ) (l : List X) :
    psi r (stepL r b i l) = stepL (rackR (opY r) (opY_bij r hr)) b i (psi r l) := by
  cases b with
  | true => rw [stepL_rackR, psi_step_true r hr]
  | false =>
    have h := psi_step_true r hr i (stepL r false i l)
    rw [stepL_tf] at h
    rw [h, ← stepL_rackR (opY r) (opY_bij r hr), stepL_ft]

lemma psi_act (hr : IsYBE r) (w : List (ℕ × Bool)) (l : List X) :
    psi r (actL r w l) = actL (rackR (opY r) (opY_bij r hr)) w (psi r l) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [actL, List.foldr_cons] at ih ⊢
    rw [psi_step r hr, ih]

lemma key (hr : IsYBE r) (w : List (ℕ × Bool)) (l : List X)
    (h : psi r (actL r w l) = psi r l) : actL r w l = l := by
  set l' := actL r w l with hl'
  rw [psi_eq_iff] at h
  have hz : J r (pushW r (U0 r) l').2 = J r (pushW r (U0 r) l).2 := by
    rw [J_pushW r hr, J_pushW r hr, h]
  obtain ⟨V, hV⟩ := mergeL r hr _ _ (by rw [length_pushW2, length_pushW2, hl', length_actL]) hz
  have e : pushW r (U0 r ++ V) l' = pushW r (U0 r ++ V) l := by
    have h1 := pushW_act r hr (U0 r ++ V) w l
    rw [← hl'] at h1
    refine Prod.ext ?_ ?_
    · rw [h1]
    · rw [pushW_append, pushW_append]; exact hV
  exact (pushW_inj2 r _ _ _ _ e).2

end Rack

end MoAux

theorem OMA.solution : type_of% @OMA.S_mo_509988.main := by
  intro X _ r hr
  refine ⟨MoAux.Y r, inferInstance, MoAux.opY r, MoAux.opY_bij r hr, MoAux.opY_LD r hr, ?_⟩
  intro n w hY x
  apply List.ofFn_injective
  rw [MoAux.ofFn_act]
  apply MoAux.key r hr
  rw [MoAux.psi_act r hr]
  have hex : ∀ {Z : Type} (m : List Z), m.length = n → ∃ y : Fin n → Z, List.ofFn y = m := by
    intro Z m h; subst h; exact ⟨m.get, List.ofFn_get m⟩
  obtain ⟨y, hy⟩ := hex (MoAux.psi r (List.ofFn x)) (by rw [MoAux.length_psi, List.length_ofFn])
  rw [← hy, ← MoAux.ofFn_act, hY]
