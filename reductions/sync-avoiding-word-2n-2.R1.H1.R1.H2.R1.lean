import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Six-state avoidance via the sizes of the first new sets

Credit: @yizhizhangxiu. The six-state step is from @qixingyiguan (#353915).
This develops the layer method of #354239. The linear-algebra argument
for triples below is due to @Qwert-ly (#353551).

The largest set through the target that can avoid it immediately has
size b in {3,4,5}. Then all pairs can avoid by round 7-b, and all triples
by round 12-b. There is growth even after restriction to sets of any
bounded size until that restriction is full. Two distinct five-sets
through the target by round two would already leave too little room.

The first test uses only nine expansions. In that test the first
five-set means that from round one onwards there are just sixteen
undecided membership bits per layer. Even the rank condition on the
witness maps is dropped in this test. For the other two tests, the
admissible maps must allow every ordered pair to reach any diagonal
point. This last condition is expressed by cuts in a 36-vertex graph.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1

open OMA.S_sync_avoiding_word_2n_2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma act_append {n k : ℕ} (δ : Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p =
      act δ v (act δ u p) := by
  simp [act, List.foldl_append]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma act_singleton {n k : ℕ} (δ : Aut n k)
    (a : Fin k) (p : Fin n) :
    act δ [a] p = δ p a :=
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_sum_eq_card {n k : ℕ} (δ : Aut n k)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    ∑ j : Fin n, ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      (S.card : ℚ) := by
  classical
  have hnat : ∑ j : Fin n, (S.filter (fun p => act δ w p = j)).card = S.card := by
    calc
      ∑ j : Fin n, (S.filter (fun p => act δ w p = j)).card
          = ∑ j : Fin n, ∑ p ∈ S, if act δ w p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ j : Fin n, if act δ w p = j then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp
      _ = S.card := by simp
  exact_mod_cast hnat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_eq_indicator_of_card_image {n k : ℕ}
    (δ : Aut n k) (S : Finset (Fin n)) (w : List (Fin k))
    (hcard : (S.image (act δ w)).card = S.card) (j : Fin n) :
    ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      if j ∈ S.image (act δ w) then 1 else 0 := by
  classical
  have hinj : Set.InjOn (act δ w) (S : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  by_cases hj : j ∈ S.image (act δ w)
  · rw [if_pos hj]
    rcases Finset.mem_image.mp hj with ⟨p0, hp0, hp0j⟩
    have hfilt : S.filter (fun p => act δ w p = j) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpj⟩
        exact hinj hp hp0 (hpj.trans hp0j.symm)
      · rintro rfl
        exact ⟨hp0, hp0j⟩
    rw [hfilt]
    simp
  · rw [if_neg hj]
    have hfilt : S.filter (fun p => act δ w p = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [hfilt]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma row_span_finrank_bound {n k : ℕ}
    (δ : Aut n k)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ))
    (w_out : List (Fin k))
    (hout : (fun j : Fin n =>
      ((S.filter (fun p => act δ w_out p = j)).card : ℚ)) ∉ H)
    (t : ℕ)
    (hHt : ∀ w : List (Fin k), w.length ≤ t →
      (fun j : Fin n =>
        ((S.filter (fun p => act δ w p = j)).card : ℚ)) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let row : List (Fin k) → (Fin n → ℚ) :=
    fun w j => ((S.filter (fun p => act δ w p = j)).card : ℚ)
  let T : Fin k → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun a =>
    { toFun := fun v j => ∑ x : Fin n, if δ x a = j then v x else 0
      map_add' := fun v1 v2 => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring }
  have hTrow : ∀ (w : List (Fin k)) (a : Fin k), T a (row w) = row (w ++ [a]) := by
    intro w a
    ext j
    change ∑ x : Fin n, (if δ x a = j then
      ((S.filter (fun p => act δ w p = x)).card : ℚ) else 0) =
      ((S.filter (fun p => act δ (w ++ [a]) p = j)).card : ℚ)
    have hnat : ∑ x : Fin n, (if δ x a = j then
        (S.filter (fun p => act δ w p = x)).card else 0) =
        (S.filter (fun p => act δ (w ++ [a]) p = j)).card := by
      calc
        ∑ x : Fin n, (if δ x a = j then
            (S.filter (fun p => act δ w p = x)).card else 0)
            = ∑ x : Fin n, ∑ p ∈ S,
                if δ x a = j ∧ act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : δ x a = j
                · rw [if_pos hx, Finset.card_filter]
                  refine Finset.sum_congr rfl fun p _ => by simp [hx]
                · simp [hx]
        _ = ∑ p ∈ S, ∑ x : Fin n,
                if δ x a = j ∧ act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S,
                if act δ (w ++ [a]) p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (act δ w p) a = j
              · rw [if_pos hpa]
                rw [Finset.sum_eq_single (act δ w p)]
                · simp [hpa]
                · intro x _ hne
                  simp [hne.symm]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxeq : act δ w p = x
                · subst hxeq; simp [hpa]
                · simp [hxeq]
        _ = (S.filter (fun p => act δ (w ++ [a]) p = j)).card := by
              rw [Finset.card_filter]
    calc
      ∑ x : Fin n, (if δ x a = j then
          ((S.filter (fun p => act δ w p = x)).card : ℚ) else 0)
          = ((∑ x : Fin n, if δ x a = j then
              (S.filter (fun p => act δ w p = x)).card else 0 : ℕ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
      _ = ((S.filter (fun p => act δ (w ++ [a]) p = j)).card : ℚ) := by
              exact_mod_cast hnat
  let L : ℕ → Submodule ℚ (Fin n → ℚ) :=
    fun i => Submodule.span ℚ { v : Fin n → ℚ | ∃ w : List (Fin k), w.length ≤ i ∧ v = row w }
  have hL_mono : ∀ i j : ℕ, i ≤ j → L i ≤ L j := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, le_trans hw hij, rfl⟩
  have hL_le_H : L t ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨w, hw, rfl⟩
    exact hHt w hw
  have hrow0_ne : row [] ≠ 0 := by
    intro hzero
    have hsum := row_sum_eq_card δ S []
    have hsum0 : ∑ j : Fin n, row [] j = 0 := by
      simp [hzero]
    have hcard0 : (S.card : ℚ) = 0 := by
      rw [← hsum]
      exact hsum0
    have hS0 : S.card = 0 := by exact_mod_cast hcard0
    omega
  have hL0 : 1 ≤ Module.finrank ℚ (L 0) := by
    have hmem : row [] ∈ L 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    have hle : Submodule.span ℚ {row []} ≤ L 0 := Submodule.span_le.mpr (by simp [hmem])
    have h1 : Module.finrank ℚ (Submodule.span ℚ {row []}) = 1 :=
      finrank_span_singleton hrow0_ne
    have hm := Submodule.finrank_mono hle
    omega
  have hstrict : ∀ i : ℕ, i < t → L i < L (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (hL_mono i (i + 1) (Nat.le_succ i))
    intro heq
    have hinv : ∀ a : Fin k, Submodule.map (T a) (L i) ≤ L i := by
      intro a
      have hstep : Submodule.map (T a) (L i) ≤ L (i + 1) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hTrow w a]
        refine Submodule.subset_span ⟨w ++ [a], ?_, rfl⟩
        simp only [List.length_append, List.length_singleton]
        omega
      rwa [← heq] at hstep
    have hall : ∀ u : List (Fin k), row u ∈ L i := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact Submodule.subset_span ⟨[], Nat.zero_le i, rfl⟩
      | append_singleton u a ih =>
        rw [← hTrow u a]
        exact hinv a (Submodule.mem_map_of_mem ih)
    have hmem_out : row w_out ∈ H := hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out))
    exact hout hmem_out
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hlt : L i < L (i + 1) := hstrict i (by omega)
      have hfl : Module.finrank ℚ (L i) < Module.finrank ℚ (L (i + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f848bad20597783a9914bb6ddd97a7319a4a7f45/reductions/sync-avoiding-word-2n-2.R1.lean (via LTS Wiki, @Qwert-ly)
private lemma triple_avoid_or_compress {n k : ℕ}
    (δ : Aut n k) (q : Fin n)
    (S : Finset (Fin n)) (hS : S.card = 3)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      (q ∉ S.image (act δ w) ∨
        (S.image (act δ w)).card < 3) := by
  classical
  have hn3 : 3 ≤ n := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  by_contra hno
  push Not at hno
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = 3 * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]
        ring }
  rcases havoid with ⟨w_av, hwav⟩
  have hout : (fun j : Fin n =>
      ((S.filter (fun p => act δ w_av p = j)).card : ℚ)) ∉ H := by
    intro hmem
    have hsum := row_sum_eq_card δ S w_av
    have hfq : S.filter (fun p => act δ w_av p = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact hwav p hp
    have heq : ∑ j : Fin n,
        ((S.filter (fun p => act δ w_av p = j)).card : ℚ) =
        3 * ((S.filter (fun p => act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    norm_num at heq
  have hHt : ∀ w : List (Fin k), w.length ≤ n - 1 →
      (fun j : Fin n =>
        ((S.filter (fun p => act δ w p = j)).card : ℚ)) ∈ H := by
    intro w hw
    rcases hno w hw with ⟨hqw, hcw⟩
    have hce : (S.image (act δ w)).card = S.card := by
      have hle : (S.image (act δ w)).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hq1 := row_eq_indicator_of_card_image δ S w hce q
    rw [if_pos hqw] at hq1
    have hsum := row_sum_eq_card δ S w
    change ∑ j : Fin n,
      ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      3 * ((S.filter (fun p => act δ w p = q)).card : ℚ)
    rw [hsum, hS, hq1]
    norm_num
  have hbound : (n - 1) + 1 ≤ Module.finrank ℚ H :=
    row_span_finrank_bound δ S (by omega) H w_av hout (n - 1) hHt
  have hH_lt : H < (⊤ : Submodule ℚ (Fin n → ℚ)) := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hout
    rw [htop]
    trivial
  have hH_fin : Module.finrank ℚ H < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    simpa [finrank_top, Module.finrank_fin_fun] using hlt
  omega


private lemma room (f : Fin 6 → Fin 6) (r : Fin 6)
    (hr : 4 ≤ (Finset.univ.image f).card) :
    3 ≤ (Finset.univ.filter fun x => f x ≠ r).card := by
  let U := Finset.univ.filter fun x => f x ≠ r
  have inc : Finset.univ.image f ⊆ insert r (U.image f) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : f x = r
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩))
  have h := hr.trans (Finset.card_le_card inc)
  have hi := Finset.card_insert_le r (U.image f)
  have hj : (U.image f).card ≤ U.card := Finset.card_image_le
  change 3 ≤ U.card
  omega
private lemma late (q : Fin 6) (D : ℕ → Finset (Finset (Fin 6)))
    (zero : ∀ S, S ∈ D 0 ↔ q ∉ S)
    (mono : ∀ i j, i ≤ j → D i ⊆ D j)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (cap : (D 2).card ≤ 55) (x y : Fin 6) (hx : x ≠ q) (hy : y ≠ q)
    (dx : Finset.univ.erase x ∈ D 2) (dy : Finset.univ.erase y ∈ D 2) : x = y := by
  by_contra xy
  let A : Finset (Fin 6) := {q,x,y}
  have ca : A.card = 3 := by
    unfold A
    rw [Finset.card_insert_of_notMem (by simp [hx.symm,hy.symm]), Finset.card_pair xy]
  let B := (Finset.univ \ A).powerset.image fun U => U ∪ A
  have sub : (Finset.univ \ D 2) ⊆ B := by
    intro S hs
    have n := (Finset.mem_sdiff.mp hs).2
    have qS : q ∈ S := by
      by_contra h
      exact n (mono 0 2 (by decide) ((zero S).2 h))
    have xS : x ∈ S := by
      by_contra h
      exact n (down 2 _ dx S (Finset.subset_erase.mpr ⟨Finset.subset_univ _,h⟩))
    have yS : y ∈ S := by
      by_contra h
      exact n (down 2 _ dy S (Finset.subset_erase.mpr ⟨Finset.subset_univ _,h⟩))
    have subA : A ⊆ S := Finset.insert_subset qS
      (Finset.insert_subset xS (Finset.singleton_subset_iff.mpr yS))
    refine Finset.mem_image.mpr ⟨S \ A,Finset.mem_powerset.mpr ?_,?_⟩
    · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    · exact Finset.sdiff_union_of_subset subA
  have h := (Finset.card_le_card sub).trans (show B.card ≤ (Finset.univ \ A).powerset.card
    from Finset.card_image_le)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), ca,
    Finset.card_univ,Fintype.card_finset,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at h
  omega

private lemma pair_deadline (q : Fin 6) (D : ℕ → Finset (Finset (Fin 6)))
    (zero : ∀ S, S ∈ D 0 ↔ q ∉ S)
    (mono : ∀ i j, i ≤ j → D i ⊆ D j)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (grow : ∀ i, ∀ S : Finset (Fin 6), S ∉ D i →
      ∃ T ∈ D (i+1), T ∉ D i ∧ T.card ≤ S.card)
    (A : Finset (Fin 6)) (ha : A ∈ D 1) (qa : q ∈ A) (P : Finset (Fin 6))
    (hp : P.card ≤ 2) : P ∈ D (7-A.card) := by
  by_contra hn
  have ca : A.card ≤ 6 := by simpa using Finset.card_le_univ A
  let F := fun i => Finset.univ.filter (fun x : Fin 6 => ({q,x} : Finset (Fin 6)) ∈ D i)
  have mf (x : Fin 6) (i : ℕ) : x ∈ F i ↔ ({q,x} : Finset (Fin 6)) ∈ D i := by simp [F]
  have init : A ⊆ F 1 := fun x hx => (mf x 1).2
    (down 1 _ ha _ (Finset.insert_subset qa (Finset.singleton_subset_iff.mpr hx)))
  have rise (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 7-A.card) : F i ⊂ F (i+1) := by
    obtain ⟨T,ht,nt,ct⟩ := grow i P (fun h => hn (mono _ _ hi h))
    have qt : q ∈ T := by
      by_contra h
      exact nt (mono _ _ (Nat.zero_le _) ((zero T).2 h))
    have c := Finset.card_erase_of_mem qt
    have pos : 0 < (T.erase q).card := by
      by_contra h
      have emp := Finset.card_eq_zero.mp (by omega : (T.erase q).card = 0)
      have et := Finset.insert_erase qt
      rw [emp] at et
      exact nt (down _ _ (mono _ _ lo ha) _ (by rw [← et]; exact Finset.singleton_subset_iff.mpr qa))
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (T.erase q).card = 1 by omega)
    have et := Finset.insert_erase qt
    rw [hx] at et
    refine ⟨fun y hy => (mf _ _).2 (mono _ _ (Nat.le_succ i) ((mf _ _).1 hy)), ?_⟩
    intro back
    exact nt (et ▸ (mf x i).1 (back ((mf x _).2 (et.symm ▸ ht))))
  have count (j : ℕ) (hj : j ≤ 7-A.card) : A.card + j ≤ (F (1+j)).card := by
    induction j with
    | zero => exact Finset.card_le_card init
    | succ j ih =>
      have h := Finset.card_lt_card (rise (1+j) (by omega) (by omega))
      rw [show 1+j+1 = 1+(j+1) by omega] at h
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt h)
  have h := (count _ le_rfl).trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at h
  omega

def H1 : Prop :=
  ∀ (q : Fin 6) (D : Fin 10 → Finset (Finset (Fin 6))),
    (∀ S, S ∈ D 0 ↔ q ∉ S) →
    (∀ i, (D i).card ≤ 53 + i.val) →
    (∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i) →
    (∀ i : Fin 9, D i.castSucc ⊂ D i.succ) →
    (∀ i : Fin 9, ∀ S : Finset (Fin 6), S ∉ D i.castSucc →
      ∃ T ∈ D i.succ, T ∉ D i.castSucc ∧ T.card ≤ S.card) →
    (∀ i : Fin 9, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 6 → Fin 6, S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 9, ∀ T : Finset (Fin 6), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
    (∀ x y : Fin 6, x ≠ q → y ≠ q → Finset.univ.erase x ∈ D 2 →
      Finset.univ.erase y ∈ D 2 → x = y) →
    (∀ P : Finset (Fin 6), P.card ≤ 2 → P ∈ D 2) →
    (∀ T : Finset (Fin 6), T.card ≤ 3 → T ∈ D 7) →
    (∀ S ∈ D 1, q ∈ S → S.card ≤ 5) →
    (∃ S ∈ D 1, q ∈ S ∧ S.card = 5) → False

def H2 : Prop :=
  ∀ (q : Fin 6) (D : Fin 11 → Finset (Finset (Fin 6))),
    (∀ S, S ∈ D 0 ↔ q ∉ S) →
    (∀ i, (D i).card ≤ 53 + i.val) →
    (∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i) →
    (∀ i : Fin 10, D i.castSucc ⊂ D i.succ) →
    (∀ i : Fin 10, ∀ S : Finset (Fin 6), S ∉ D i.castSucc →
      ∃ T ∈ D i.succ, T ∉ D i.castSucc ∧ T.card ≤ S.card) →
    (∀ i : Fin 10, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 10, ∀ T : Finset (Fin 6), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
    (∀ r : Fin 6, ∀ C : Finset (Fin 6 × Fin 6), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        (f p.1,f p.2) ∉ C ∧ ∀ j : Fin 10, ∀ T : Finset (Fin 6),
          T.image f ∈ D j.castSucc → T ∈ D j.succ) →
    (∀ x y : Fin 6, x ≠ q → y ≠ q → Finset.univ.erase x ∈ D 2 →
      Finset.univ.erase y ∈ D 2 → x = y) →
    (∀ P : Finset (Fin 6), P.card ≤ 2 → P ∈ D 3) →
    (∀ T : Finset (Fin 6), T.card ≤ 3 → T ∈ D 8) →
    (∀ S ∈ D 1, q ∈ S → S.card ≤ 4) →
    (∃ S ∈ D 1, q ∈ S ∧ S.card = 4) → False

def H3 : Prop :=
  ∀ (q : Fin 6) (D : Fin 11 → Finset (Finset (Fin 6))),
    (∀ S, S ∈ D 0 ↔ q ∉ S) →
    (∀ i, (D i).card ≤ 53 + i.val) →
    (∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i) →
    (∀ i : Fin 10, D i.castSucc ⊂ D i.succ) →
    (∀ i : Fin 10, ∀ S : Finset (Fin 6), S ∉ D i.castSucc →
      ∃ T ∈ D i.succ, T ∉ D i.castSucc ∧ T.card ≤ S.card) →
    (∀ i : Fin 10, ∀ S ∈ D i.succ, S ∉ D i.castSucc →
      ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i.castSucc ∧
        ∀ j : Fin 10, ∀ T : Finset (Fin 6), T.image f ∈ D j.castSucc → T ∈ D j.succ) →
    (∀ r : Fin 6, ∀ C : Finset (Fin 6 × Fin 6), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        (f p.1,f p.2) ∉ C ∧ ∀ j : Fin 10, ∀ T : Finset (Fin 6),
          T.image f ∈ D j.castSucc → T ∈ D j.succ) →
    (∀ x y : Fin 6, x ≠ q → y ≠ q → Finset.univ.erase x ∈ D 2 →
      Finset.univ.erase y ∈ D 2 → x = y) →
    (∀ P : Finset (Fin 6), P.card ≤ 2 → P ∈ D 4) →
    (∀ T : Finset (Fin 6), T.card ≤ 3 → T ∈ D 9) →
    (∀ S ∈ D 1, q ∈ S → S.card ≤ 3) →
    (∃ S ∈ D 1, q ∈ S ∧ S.card = 3) → False

theorem main : H1 → H2 → H3 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1.H2 := by
  classical
  intro h₁ h₂ h₃ δ hs hr rk q
  have avoid : ∃ w : List (Fin 36), ∀ p, act δ w p ≠ q := by
    obtain ⟨u,x,hx⟩ := hr
    obtain ⟨z,hz⟩ := exists_ne q
    obtain ⟨v,hv⟩ := hs x z
    refine ⟨u ++ v,fun p => ?_⟩
    rw [act_append,hx,hv]
    exact hz
  by_contra no
  let D := fun i : ℕ => (Finset.univ : Finset (Finset (Fin 6))).filter
    (fun S => ∃ w : List (Fin 36), w.length ≤ i ∧ ∀ p ∈ S, act δ w p ≠ q)
  have mem (i : ℕ) (S : Finset (Fin 6)) : S ∈ D i ↔
      ∃ w : List (Fin 36), w.length ≤ i ∧ ∀ p ∈ S, act δ w p ≠ q := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
  have zero (S : Finset (Fin 6)) : S ∈ D 0 ↔ q ∉ S := by
    rw [mem]
    constructor
    · rintro ⟨w, hw, av⟩ h
      cases w with
      | nil => exact av q h rfl
      | cons a w => simp at hw
    · exact fun h => ⟨[], le_rfl, fun p hp e => h ((show p = q from e) ▸ hp)⟩
  have down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i := by
    intro i S h T sub
    obtain ⟨w,hw,av⟩ := (mem i S).1 h
    exact (mem i T).2 ⟨w,hw,fun p hp => av p (sub hp)⟩
  have mono (i j : ℕ) (h : i ≤ j) : D i ⊆ D j := by
    intro S hS
    obtain ⟨w,hw,av⟩ := (mem i S).1 hS
    exact (mem j S).2 ⟨w, hw.trans h, av⟩
  have valid (a : Fin 36) (j : ℕ) (T : Finset (Fin 6))
      (ht : T.image (fun p => δ p a) ∈ D j) : T ∈ D (j+1) := by
    obtain ⟨w,hw,av⟩ := (mem j _).1 ht
    exact (mem (j+1) T).2 ⟨a::w, Nat.succ_le_succ hw,
      fun p hp => av (δ p a) (Finset.mem_image_of_mem _ hp)⟩
  have maps : ∀ i, ∀ S ∈ D (i+1), S ∉ D i →
      ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        S.image f ∈ D i ∧ ∀ j, ∀ T : Finset (Fin 6), T.image f ∈ D j → T ∈ D (j+1) := by
    intro i S hS hn
    obtain ⟨w,hw,av⟩ := (mem _ S).1 hS
    cases w with
    | nil => exact (hn ((mem i S).2 ⟨[], Nat.zero_le _, av⟩)).elim
    | cons a w =>
      refine ⟨fun p => δ p a, rk a, (mem i _).2 ⟨w, Nat.le_of_succ_le_succ hw, ?_⟩, valid a⟩
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact av p hp
  have full : Finset.univ ∉ D 10 := by
    intro hu
    obtain ⟨w,hw,av⟩ := (mem _ _).1 hu
    exact no ⟨w,hw,fun p => av p (Finset.mem_univ _)⟩
  -- Stationarity below a cardinality cutoff is enough for all sets up to that size.
  have grow (i : ℕ) (S : Finset (Fin 6)) (hn : S ∉ D i) :
      ∃ T ∈ D (i+1), T ∉ D i ∧ T.card ≤ S.card := by
    by_contra fail
    have back (U : Finset (Fin 6)) (size : U.card ≤ S.card) (hu : U ∈ D (i+1)) :
        U ∈ D i := by
      by_contra n
      exact fail ⟨U,hu,n,size⟩
    have all (w : List (Fin 36)) (U : Finset (Fin 6)) (size : U.card ≤ S.card)
        (av : ∀ p ∈ U, act δ w p ≠ q) : U ∈ D i := by
      induction w generalizing U with
      | nil => exact (mem i U).2 ⟨[],Nat.zero_le _,av⟩
      | cons a w ih =>
        apply back U size
        apply valid a
        apply ih _ (Finset.card_image_le.trans size)
        intro y hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        exact av p hp
    obtain ⟨w,hw⟩ := avoid
    exact hn (all w S le_rfl (fun p _ => hw p))
  have step (i : ℕ) (hi : i < 10) : D i ⊂ D (i+1) := by
    obtain ⟨T,hT,hn,_⟩ := grow i Finset.univ (fun h => full (mono i 10 hi.le h))
    exact ⟨mono i _ (Nat.le_succ _),fun h => hn (h hT)⟩
  have cap (i : ℕ) (hi : i ≤ 10) : (D i).card ≤ 53 + i := by
    have last : D 10 ⊂ Finset.univ := ⟨Finset.subset_univ _,
      fun sub => full (sub (Finset.mem_univ _))⟩
    have h10 := Finset.card_lt_card last
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h10
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i lt ih =>
      have hd := Finset.card_lt_card (step i lt)
      omega
  -- A necessary condition even for partial lists of admissible maps.
  -- It can be tested using a directed graph on the 36 ordered pairs.
  have escape (r : Fin 6) (C : Finset (Fin 6 × Fin 6)) (hc : C.Nonempty) (nr : (r,r) ∉ C) :
      ∃ p ∈ C, ∃ a : Fin 36, (δ p.1 a,δ p.2 a) ∉ C := by
    by_contra! closed
    have inv (w : List (Fin 36)) (p : Fin 6 × Fin 6) (hp : p ∈ C) :
        (act δ w p.1,act δ w p.2) ∈ C := by
      induction w generalizing p with
      | nil => exact hp
      | cons a w ih => exact ih _ (closed p hp a)
    obtain ⟨p,hp⟩ := hc
    obtain ⟨u,x,hx⟩ := hr
    obtain ⟨v,hv⟩ := hs x r
    apply nr
    have h := inv (u ++ v) p hp
    rwa [act_append,act_append,hx,hx,hv] at h
  have cuts : ∀ r : Fin 6, ∀ C : Finset (Fin 6 × Fin 6), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f : Fin 6 → Fin 6, 4 ≤ (Finset.univ.image f).card ∧
        (f p.1,f p.2) ∉ C ∧ ∀ j : Fin 10, ∀ T : Finset (Fin 6),
          T.image f ∈ D j.val → T ∈ D (j.val+1) := by
    intro r C hc nr
    obtain ⟨p,hp,a,ha⟩ := escape r C hc nr
    exact ⟨p,hp,fun z => δ z a,rk a,ha,fun j => valid a j.val⟩
  have one := late q D zero mono down (cap 2 (by decide))
  -- Maximize the number of states avoided at once by a letter moving q.
  let W := (D 1).filter fun S => q ∈ S
  obtain ⟨S,hS,nS⟩ := Finset.exists_of_ssubset (step 0 (by decide))
  have qS : q ∈ S := by simpa [zero] using nS
  obtain ⟨A,hw,top⟩ := Finset.exists_max_image W Finset.card
    ⟨S,Finset.mem_filter.mpr ⟨hS,qS⟩⟩
  obtain ⟨ha,qa⟩ := Finset.mem_filter.mp hw
  have hi : A.card ≤ 5 := by
    have p : A ⊂ Finset.univ := ⟨Finset.subset_univ _,fun h =>
      full (mono 1 10 (by decide) (down 1 A ha _ h))⟩
    have z := Finset.card_lt_card p
    rw [Finset.card_univ,Fintype.card_fin] at z
    omega
  have lo : 3 ≤ A.card := by
    obtain ⟨f,hf,hsf,v⟩ := maps 0 S hS nS
    let V := Finset.univ.filter fun p => f p ≠ q
    have qv : q ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun he => (zero _).1 hsf (he ▸ Finset.mem_image_of_mem f qS)⟩
    have hv : V ∈ D 1 := by
      apply v 0
      apply (zero _).2
      intro h
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hp).2 he
    exact (room f q hf).trans (top V (Finset.mem_filter.mpr ⟨hv,qv⟩))
  have pairs := pair_deadline q D zero mono down grow A ha qa
  have triples (T : Finset (Fin 6)) (ht : T.card ≤ 3) : T ∈ D (12-A.card) := by
    by_cases small : T.card ≤ 2
    · exact mono _ _ (by omega) (pairs T small)
    obtain ⟨w,hw⟩ := avoid
    obtain ⟨u,len,hu⟩ := triple_avoid_or_compress δ q T (by omega) ⟨w,fun p _ => hw p⟩
    apply (mem _ _).2
    rcases hu with out | comp
    · exact ⟨u,by omega,fun p hp he => out (he ▸ Finset.mem_image_of_mem _ hp)⟩
    · obtain ⟨v,lv,av⟩ := (mem _ _).1 (pairs _ (Nat.le_of_lt_succ comp))
      refine ⟨u ++ v,by rw [List.length_append]; omega,fun p hp => ?_⟩
      rw [act_append]
      exact av _ (Finset.mem_image_of_mem _ hp)
  have maximum : ∀ S ∈ D 1, q ∈ S → S.card ≤ A.card :=
    fun T hT qt => top T (Finset.mem_filter.mpr ⟨hT,qt⟩)
  have casesA : A.card = 5 ∨ A.card = 4 ∨ A.card = 3 := by omega
  rcases casesA with h | h | h
  · rw [h] at pairs triples maximum
    refine h₁ q (fun i => D i.val) zero (fun i => cap i.val (by omega))
      (fun i => down i.val) (fun i => step i.val (by omega)) (fun i => grow i.val) ?_
      one pairs triples maximum ⟨A,ha,qa,h⟩
    intro i T ht n
    obtain ⟨f,_,htf,v⟩ := maps i.val T ht n
    exact ⟨f,htf,fun j => v j.val⟩
  · rw [h] at pairs triples maximum
    refine h₂ q (fun i => D i.val) zero (fun i => cap i.val (by omega))
      (fun i => down i.val) (fun i => step i.val i.isLt) (fun i => grow i.val) ?_
      cuts one pairs triples maximum ⟨A,ha,qa,h⟩
    intro i T ht n
    obtain ⟨f,hf,htf,v⟩ := maps i.val T ht n
    exact ⟨f,hf,htf,fun j => v j.val⟩
  · rw [h] at pairs triples maximum
    refine h₃ q (fun i => D i.val) zero (fun i => cap i.val (by omega))
      (fun i => down i.val) (fun i => step i.val i.isLt) (fun i => grow i.val) ?_
      cuts one pairs triples maximum ⟨A,ha,qa,h⟩
    intro i T ht n
    obtain ⟨f,hf,htf,v⟩ := maps i.val T ht n
    exact ⟨f,hf,htf,fun j => v j.val⟩

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H2_R1
