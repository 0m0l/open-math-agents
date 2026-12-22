import OMAStatements.S_mo_112504
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace OMA.Helper
open OMA.S_mo_112504

theorem part1 : ((∀ i : Fin 14, classK_Ptilde i + classB i = 2 * classC' i + 3 * classH' i + classE i) ∧
     (∀ i : Fin 14, classK_Ptilde i + classB i - 2 * classH' i = classL i) ∧
     (∀ i : Fin 14, classL i = classP i + classC' i) ∧
     (∀ i : Fin 14, classP i = classC' i + classH i) ∧
     intPair classC' classC' = -3 ∧
     intPair classD classC' = 0 ∧
     intPair classP classC' = 0 ∧
     intPair classP classE = 0 ∧
     intPair classL classC' = -3 ∧
     intPair classD classD = 3 ∧
     intPair classP classP = 4 ∧
     intPair classL classL = 1 ∧
     (∀ m k : ℕ, k < m →
       intPair (fun i => (m : ℤ) * classL i - (k : ℤ) * classC' i) classC' =
         -3 * ((m : ℤ) - (k : ℤ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try decide
  intro m k _
  simp [intPair, classL, classC', classH', classH, classE, Fin.sum_univ_succ]
  ring

theorem part2 {k R : Type*} [CommRing k] [CommRing R] (φ : k →+* R) (Z : Z2GradedAlgebra φ)
    (h : IsFinitelyGeneratedSub φ (fun _ => True)) : IsFinitelyGeneratedSub φ Z.even := by
  obtain ⟨S, -, hS⟩ := h
  choose e o he ho hr using Z.decomp
  have neg_even : ∀ {x}, Z.even x → Z.even (-x) := by
    intro x hx
    have := Z.even_mul_even (Z.scalar_even (-1)) hx
    simpa using this
  have neg_odd : ∀ {x}, Z.odd x → Z.odd (-x) := by
    intro x hx
    have := Z.even_mul_odd (Z.scalar_even (-1)) hx
    simpa using this
  have zero_odd : Z.odd 0 := by
    have := Z.odd_add (ho 0) (neg_odd (ho 0))
    simpa using this
  obtain ⟨T, hT⟩ : ∃ T : List R, T = S.map e ++ S.flatMap (fun s => S.map fun t => o s * o t) := ⟨_, rfl⟩
  have Tmem : ∀ {a}, a ∈ T → Z.even a := by
    intro a hs
    simp only [hT, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    rcases hs with ⟨s, -, rfl⟩ | ⟨s, -, t, -, rfl⟩
    · exact he s
    · exact Z.odd_mul_odd (ho s) (ho t)
  have Teven : ∀ {a}, GeneratedBy φ T a → Z.even a := by
    intro a ha
    induction ha with
    | scalar c => exact Z.scalar_even c
    | gen hs => exact Tmem hs
    | add _ _ h1 h2 => exact Z.even_add h1 h2
    | mul _ _ h1 h2 => exact Z.even_mul_even h1 h2
  have gzero : GeneratedBy φ T 0 := by
    have := GeneratedBy.scalar (φ := φ) (S := T) 0
    simpa using this
  have key : ∀ x, GeneratedBy φ S x → ∃ a y, GeneratedBy φ T a ∧ (Z.odd y ∧ ∀ z, (Z.odd z ∧ ∀ s ∈ S, GeneratedBy φ T (z * o s)) → GeneratedBy φ T (y * z)) ∧ x = a + y := by
    intro x hx
    induction hx with
    | scalar c => exact ⟨φ c, 0, .scalar c, ⟨zero_odd, fun z _ => by simpa using gzero⟩, by simp⟩
    | @gen s hs =>
      refine ⟨e s, o s, .gen ?_, ⟨ho s, fun z hz => ?_⟩, hr s⟩
      · simp only [hT, List.mem_append, List.mem_map, List.mem_flatMap]
        exact Or.inl ⟨s, hs, rfl⟩
      · rw [mul_comm]; exact hz.2 s hs
    | add _ _ ih1 ih2 =>
      obtain ⟨a, y, ha, hy, rfl⟩ := ih1
      obtain ⟨a', y', ha', hy', rfl⟩ := ih2
      refine ⟨a + a', y + y', .add ha ha', ⟨Z.odd_add hy.1 hy'.1, fun z hz => ?_⟩, by ring⟩
      rw [add_mul]; exact .add (hy.2 z hz) (hy'.2 z hz)
    | mul _ _ ih1 ih2 =>
      obtain ⟨a, y, ha, hy, rfl⟩ := ih1
      obtain ⟨a', y', ha', hy', rfl⟩ := ih2
      have hy'O : Z.odd y' ∧ ∀ s ∈ S, GeneratedBy φ T (y' * o s) := by
        refine ⟨hy'.1, fun s hs => hy'.2 _ ⟨ho s, fun t ht => .gen ?_⟩⟩
        simp only [hT, List.mem_append, List.mem_map, List.mem_flatMap]
        exact Or.inr ⟨s, hs, t, ht, rfl⟩
      refine ⟨a * a' + y * y', a * y' + a' * y, .add (.mul ha ha') (hy.2 y' hy'O),
        ⟨Z.odd_add (Z.even_mul_odd (Teven ha) hy'.1) (Z.even_mul_odd (Teven ha') hy.1),
          fun z hz => ?_⟩, by ring⟩
      rw [add_mul, mul_assoc, mul_assoc]
      exact .add (.mul ha (hy'.2 z hz)) (.mul ha' (hy.2 z hz))
  refine ⟨T, fun s hs => Tmem hs, fun x hx => ?_⟩
  obtain ⟨a, y, ha, hy, rfl⟩ := key x (hS x trivial)
  have hyeven : Z.even y := by
    have := Z.even_add hx (neg_even (Teven ha))
    simpa using this
  have := Z.disjoint y hyeven hy.1
  subst this
  simpa using ha

theorem sum_mul_lists {R : Type*} [CommRing R] (f g : List (ℕ × R)) :
    (f.map Prod.snd).sum * (g.map Prod.snd).sum =
      ((f.flatMap fun p => g.map fun q => (p.1 + q.1, p.2 * q.2)).map Prod.snd).sum := by
  induction f with
  | nil => simp
  | cons p f ih =>
    simp [List.flatMap_cons, add_mul, ih, List.sum_map_mul_left, Function.comp_def]

theorem val_sum {R : Type*} [CommRing R] (val : R → ℕ)
    (val_add : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (val x) (val y) ≤ val (x + y))
    (K D : ℕ) (L : List R) (hL : ∀ z ∈ L, z ≠ 0 → K ≤ D * val z) (hs : L.sum ≠ 0) :
    K ≤ D * val L.sum := by
  induction L with
  | nil => simp at hs
  | cons z L ih =>
    simp only [List.sum_cons] at hs ⊢
    by_cases hz : z = 0
    · subst hz; simp only [zero_add] at hs ⊢
      exact ih (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hs
    by_cases hL0 : L.sum = 0
    · rw [hL0, add_zero]; exact hL z List.mem_cons_self hz
    have h := val_add hz hL0 hs
    have h1 := hL z List.mem_cons_self hz
    have h2 := ih (fun w hw => hL w (List.mem_cons_of_mem _ hw)) hL0
    rcases le_total (val z) (val L.sum) with h3 | h3
    · rw [min_eq_left h3] at h
      exact le_trans h1 (Nat.mul_le_mul_left D h)
    · rw [min_eq_right h3] at h
      exact le_trans h2 (Nat.mul_le_mul_left D h)

theorem part3 {k R : Type*} [CommRing k] [CommRing R] (φ : k →+* R) (P : R → Prop)
    (slope bound : ℕ) (hA : Nonempty (GradedValuationSubalgebra φ P slope bound)) :
    ¬ IsFinitelyGeneratedSub φ P := by
  obtain ⟨A⟩ := hA
  rintro ⟨S, hSP, hS⟩
  have hD : ∃ D : ℕ, ∀ s ∈ S, ∃ f : List (ℕ × R),
      (∀ p ∈ f, A.piece p.1 p.2 ∧ p.1 ≤ D) ∧ s = (f.map Prod.snd).sum := by
    clear hS
    induction S with
    | nil => exact ⟨0, by simp⟩
    | cons s S ih =>
      obtain ⟨D, hD⟩ := ih (fun t ht => hSP t (List.mem_cons_of_mem _ ht))
      obtain ⟨f, hf, hfs⟩ := A.piece_decomp s (hSP s List.mem_cons_self)
      refine ⟨D + (f.map Prod.fst).sum, ?_⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · refine ⟨f, fun p hp => ⟨hf p hp, ?_⟩, hfs⟩
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hp)
        omega
      · obtain ⟨g, hg, hgs⟩ := hD t ht
        exact ⟨g, fun p hp => ⟨(hg p hp).1, by have := (hg p hp).2; omega⟩, hgs⟩
  obtain ⟨D, hD⟩ := hD
  have key : ∀ x, GeneratedBy φ S x → ∃ f : List (ℕ × R),
      (∀ p ∈ f, A.piece p.1 p.2 ∧ (p.2 ≠ 0 → D * slope * p.1 + p.1 ≤ D * A.val p.2)) ∧
        x = (f.map Prod.snd).sum := by
    intro x hx
    induction hx with
    | scalar c => exact ⟨[(0, φ c)], by simp [A.scalar_piece c], by simp⟩
    | @gen s hs =>
      obtain ⟨f, hf, hfs⟩ := hD s hs
      refine ⟨f, fun p hp => ⟨(hf p hp).1, fun hne => ?_⟩, hfs⟩
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · rw [h0]; simp
      · have h1 := A.excess_pos hpos (hf p hp).1 hne
        have h2 := (hf p hp).2
        nlinarith
    | add _ _ ih1 ih2 =>
      obtain ⟨f, hf, rfl⟩ := ih1
      obtain ⟨g, hg, rfl⟩ := ih2
      refine ⟨f ++ g, fun p hp => ?_, by simp⟩
      rcases List.mem_append.1 hp with h | h
      exacts [hf p h, hg p h]
    | mul _ _ ih1 ih2 =>
      obtain ⟨f, hf, rfl⟩ := ih1
      obtain ⟨g, hg, rfl⟩ := ih2
      refine ⟨f.flatMap fun p => g.map fun q => (p.1 + q.1, p.2 * q.2), ?_, sum_mul_lists f g⟩
      intro r hr
      simp only [List.mem_flatMap, List.mem_map] at hr
      obtain ⟨p, hp, q, hq, rfl⟩ := hr
      refine ⟨A.piece_mul (hf p hp).1 (hg q hq).1, fun hne => ?_⟩
      have hp0 : p.2 ≠ 0 := by rintro h; apply hne; simp [h]
      have hq0 : q.2 ≠ 0 := by rintro h; apply hne; simp [h]
      have e := A.val_mul hne
      have h1 := (hf p hp).2 hp0
      have h2 := (hg q hq).2 hq0
      simp only at e ⊢
      rw [e]; nlinarith
  obtain ⟨m, hm, x, hxm, hx0, hxv⟩ := A.sharp (D * bound + 1)
  obtain ⟨f, hf, hfx⟩ := key x (hS x (A.piece_sub hxm))
  have hneg : A.piece m (-x) := by
    have := A.piece_mul (A.scalar_piece (-1)) hxm
    simpa using this
  have hdir := A.piece_direct ((m, -x) :: f) (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hneg
      · exact (hf p hp).1) (by simp [← hfx]) m
  rw [List.filter_cons_of_pos (by simp), List.map_cons, List.sum_cons] at hdir
  have hx' : x = ((f.filter fun p => p.1 == m).map Prod.snd).sum := by
    simp only at hdir
    exact neg_add_eq_zero.1 hdir
  have hb := val_sum A.val A.val_add (D * slope * m + m) D
    ((f.filter fun p => p.1 == m).map Prod.snd) (by
      intro z hz hz0
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hz
      obtain ⟨p, ⟨hp, hpm⟩, rfl⟩ := hz
      have := (hf p hp).2 hz0
      rw [hpm] at this
      exact this) (by rw [← hx']; exact hx0)
  rw [← hx'] at hb
  have := Nat.mul_le_mul_left D hxv
  nlinarith

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_112504.main := by
  refine ⟨part1, fun φ Z h => part2 φ Z h, fun φ P s b h => part3 φ P s b h, ?_⟩
  intro k R _ _ φ Z h
  have h1 := part3 φ Z.even 1 1 h
  exact ⟨h1, fun h2 => h1 (part2 φ Z h2)⟩
