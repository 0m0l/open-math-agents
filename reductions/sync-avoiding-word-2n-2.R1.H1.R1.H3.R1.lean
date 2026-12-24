import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-!
# Seven states: ruling out a four-element fibre at the target

Credit: @yizhizhangxiu. Parent by @qixingyiguan (#353915).
The row argument of @Qwert-ly (#353551) is used at sizes three and four.
The pair count follows #355176.

Write d(X) for the cost of avoiding q from X. Suppose a letter m moves q
and has four preimages of q. Its range S has size four. Off the pair
P = {q,m(q)}, every element of S has exactly one preimage.

Consider the maps obtained by applying at most one letter and then m.
If d(P) is at least three, all these maps preserve P. The other two
points cannot both stay outside P, by strong connectivity and the unique
preimages. One can send both into P in at most three such moves.

Otherwise all pairs have cost at most three. Images of S under two
letters still have size four. The preimage of P in S has cost at most
two, since otherwise its complement in S would be invariant. This leaves
just one possible expensive triple inside S. It must be preserved by
every return map, forcing a common fixed point.

The remaining tests use a capped distance on subsets. Alphabet size
and words have disappeared. All moves must respect the same distance,
and the allowed maps have to pass cuts on the ordered pairs.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1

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
private lemma avoid_or_compress {n k r : ℕ} (pos : 0 < r)
    (δ : Aut n k) (q : Fin n)
    (S : Finset (Fin n)) (hS : S.card = r)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      (q ∉ S.image (act δ w) ∨
        (S.image (act δ w)).card < r) := by
  classical
  by_contra hno
  push Not at hno
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = (r : ℚ) * v q }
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
        (r : ℚ) * ((S.filter (fun p => act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    have nz : (r : ℚ) ≠ 0 := by positivity
    simp [nz] at heq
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
      (r : ℚ) * ((S.filter (fun p => act δ w p = q)).card : ℚ)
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


private lemma room (f : Fin 7 → Fin 7) (r : Fin 7)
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

private lemma pair_deadline (q : Fin 7) (D : ℕ → Finset (Finset (Fin 7)))
    (zero : ∀ S, S ∈ D 0 ↔ q ∉ S)
    (mono : ∀ i j, i ≤ j → D i ⊆ D j)
    (down : ∀ i, ∀ S ∈ D i, ∀ T, T ⊆ S → T ∈ D i)
    (grow : ∀ i, ∀ S : Finset (Fin 7), S ∉ D i →
      ∃ T ∈ D (i+1), T ∉ D i ∧ T.card ≤ S.card)
    (A : Finset (Fin 7)) (ha : A ∈ D 1) (qa : q ∈ A) (P : Finset (Fin 7))
    (hp : P.card ≤ 2) : P ∈ D (8-A.card) := by
  by_contra hn
  have ca : A.card ≤ 7 := by simpa using Finset.card_le_univ A
  let F := fun i => Finset.univ.filter (fun x : Fin 7 => ({q,x} : Finset (Fin 7)) ∈ D i)
  have mf (x : Fin 7) (i : ℕ) : x ∈ F i ↔ ({q,x} : Finset (Fin 7)) ∈ D i := by simp [F]
  have init : A ⊆ F 1 := fun x hx => (mf x 1).2
    (down 1 _ ha _ (Finset.insert_subset qa (Finset.singleton_subset_iff.mpr hx)))
  have rise (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 8-A.card) : F i ⊂ F (i+1) := by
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
  have count (j : ℕ) (hj : j ≤ 8-A.card) : A.card + j ≤ (F (1+j)).card := by
    induction j with
    | zero => exact Finset.card_le_card init
    | succ j ih =>
      have h := Finset.card_lt_card (rise (1+j) (by omega) (by omega))
      rw [show 1+j+1 = 1+(j+1) by omega] at h
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt h)
  have h := (count _ le_rfl).trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at h
  omega

private lemma exit_point (δ : Aut 7 49) (hs : Strong δ) (q : Fin 7)
    (V : Finset (Fin 7)) (v : V.Nonempty) (out : q ∉ V) :
    ∃ x ∈ V, ∃ a, δ x a ∉ V := by
  by_contra! h
  have stay (w : List (Fin 49)) (x : Fin 7) (hx : x ∈ V) : act δ w x ∈ V := by
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih => exact ih _ (h x hx a)
  obtain ⟨x,hx⟩ := v
  obtain ⟨w,hw⟩ := hs x q
  exact out (hw ▸ stay w x hx)

-- On the part of the range with singleton fibres, invariance under
-- all short returns already implies invariance under every letter.
private lemma escape_return (δ : Aut 7 49) (hs : Strong δ) (q : Fin 7)
    (m : Fin 7 → Fin 7) (V : Finset (Fin 7)) (v : V.Nonempty) (out : q ∉ V)
    (unique : ∀ x y, m x ∈ V → m x = m y → x = y) :
    ∃ x ∈ V, ∃ w : List (Fin 49), w.length ≤ 1 ∧ m (act δ w x) ∉ V := by
  by_contra! stay
  have inv (x : Fin 7) (hx : x ∈ V) : m x ∈ V := stay x hx [] (by decide)
  have eq : V.image m = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact inv x hx
    · exact (Finset.card_image_iff.mpr (fun x hx y _ h => unique x y (inv x hx) h)).ge
  obtain ⟨x,hx,a,ha⟩ := exit_point δ hs q V v out
  have h : m (δ x a) ∈ V := stay x hx [a] (by simp)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (eq.symm ▸ h : m (δ x a) ∈ V.image m)
  exact ha (unique (δ x a) y h he.symm ▸ hy)

-- A pair of cost at least two contains q and another preimage of q.
private lemma pair_return (q : Fin 7) (m : Fin 7 → Fin 7)
    (d : Finset (Fin 7) → ℕ)
    (zero : ∀ S, d S = 0 ↔ q ∉ S)
    (move : ∀ S, d S ≤ 1 + d (S.image m))
    (S : Finset (Fin 7)) (sz : S.card ≤ 2) (hd : 2 ≤ d S) (mq : m q ≠ q) :
    S.image m = {q,m q} := by
  have hq : q ∈ S := by by_contra h; have := (zero S).2 h; omega
  have hq' : q ∈ S.image m := by
    by_contra h
    have := (zero _).2 h
    have := move S
    omega
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset hq'
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem m hq))
  · rw [Finset.card_pair mq.symm]
    exact Finset.card_image_le.trans sz

private lemma small_fibre (q : Fin 7) (m : Fin 7 → Fin 7)
    (rk : 4 ≤ (Finset.univ.image m).card)
    (three : (Finset.univ.filter fun p => m p ≠ q).card = 3)
    (hq : q ∈ Finset.univ.image m) :
    (Finset.univ.image m).card = 4 ∧
      ∀ x y, m x ≠ q → m x = m y → x = y := by
  let A := Finset.univ.filter fun p => m p ≠ q
  have eq : A.image m = (Finset.univ.image m).erase q := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro h
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hne⟩,rfl⟩
  have ca : A.card = 3 := three
  have c : (A.image m).card ≤ A.card := Finset.card_image_le
  have e := congrArg Finset.card eq
  rw [Finset.card_erase_of_mem hq] at e
  refine ⟨by omega,fun x y hx he => ?_⟩
  have inj := Finset.card_image_iff.mp (show (A.image m).card = A.card by omega)
  exact inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hx⟩) he

private lemma high_pair (δ : Aut 7 49) (hs : Strong δ) (q : Fin 7)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (d : Finset (Fin 7) → ℕ)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (move : ∀ X, d X ≤ 1 + d (X.image m))
    (cost : ∀ (w : List (Fin 49)) X, d X ≤ w.length + d (X.image (act δ w)))
    (inj : ∀ x y, m x ≠ q → m x = m y → x = y)
    (S : Finset (Fin 7)) (eq : S = Finset.univ.image m) (cs : S.card = 4)
    (qs : q ∈ S) (slow : 12 ≤ d S)
    (high : 3 ≤ d {q,m q}) (bound : d {q,m q} ≤ 5) : False := by
  let P : Finset (Fin 7) := {q,m q}
  let V := S \ P
  let g := fun (w : List (Fin 49)) x => m (act δ w x)
  have cp : P.card = 2 := Finset.card_pair mq.symm
  have qp : q ∈ P := Finset.mem_insert_self _ _
  have sub : P ⊆ S := Finset.insert_subset qs (Finset.singleton_subset_iff.mpr
    (eq.symm ▸ Finset.mem_image_of_mem m (Finset.mem_univ q)))
  have cv : V.card = 2 := by
    unfold V
    rw [Finset.card_sdiff_of_subset sub,cs,cp]
  have out : q ∉ V := fun h => (Finset.mem_sdiff.mp h).2 qp
  have uniq (x y : Fin 7) (h : m x ∈ V) (e : m x = m y) : x = y :=
    inj x y (fun he => out (he ▸ h)) e
  have toS (w : List (Fin 49)) (z : Fin 7) : g w z ∈ S := by
    rw [eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have lower (w : List (Fin 49)) (l : w.length ≤ 1) (X : Finset (Fin 7)) :
      d X ≤ 2 + d (X.image (g w)) := by
    have a := cost w X
    have b := move (X.image (act δ w))
    rw [Finset.image_image] at b
    change d (X.image (act δ w)) ≤ 1 + d (X.image (g w)) at b
    omega
  change 3 ≤ d P at high
  change d P ≤ 5 at bound
  have fixP (w : List (Fin 49)) (l : w.length ≤ 1) : P.image (g w) = P := by
    have a := cost w P
    have e := pair_return q m d zero move (P.image (act δ w))
      (Finset.card_image_le.trans cp.le) (by omega) mq
    rw [Finset.image_image] at e
    exact e
  -- At least one extra point can be absorbed in a single short return.
  obtain ⟨x,hx,w,l,h⟩ := escape_return δ hs q m V
    (Finset.card_pos.mp (by omega)) out uniq
  have hit : g w x ∈ P := by
    by_contra n
    exact h (Finset.mem_sdiff.mpr ⟨toS _ _,n⟩)
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (V.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hx,cv])
  have le : S.image (g w) ⊆ insert (g w y) P := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    by_cases tp : t ∈ P
    · exact Finset.mem_insert_of_mem ((fixP w l) ▸ Finset.mem_image_of_mem (g w) tp)
    by_cases tx : t = x
    · subst t; exact Finset.mem_insert_of_mem hit
    have ty : t ∈ V.erase x :=
      Finset.mem_erase.mpr ⟨tx,Finset.mem_sdiff.mpr ⟨ht,tp⟩⟩
    rw [hy,Finset.mem_singleton] at ty
    subst t
    exact Finset.mem_insert_self _ _
  have big : 10 ≤ d (insert (g w y) P) := by
    have := mono _ _ le
    have := lower w l S
    omega
  let W := V.filter fun z => 8 ≤ d (insert z P)
  have inside (u : List (Fin 49)) (z : Fin 7) (a : 6 ≤ d (insert (g u z) P)) :
      g u z ∈ V := by
    refine Finset.mem_sdiff.mpr ⟨toS _ _,fun hp => ?_⟩
    rw [Finset.insert_eq_of_mem hp] at a
    omega
  have mem : g w y ∈ W := Finset.mem_filter.mpr ⟨inside w y (by omega),by omega⟩
  have ws : W ⊆ V := Finset.filter_subset _ _
  obtain ⟨z,hz,u,lu,miss⟩ := escape_return δ hs q m W ⟨_,mem⟩
    (fun hq => out (ws hq)) (fun a b ha => uniq a b (ws ha))
  have go := lower u lu (insert z P)
  rw [Finset.image_insert,fixP u lu] at go
  have hz8 := (Finset.mem_filter.mp hz).2
  have gv := inside u z (by omega)
  have short : d (insert (g u z) P) < 8 :=
    lt_of_not_ge fun h8 => miss (Finset.mem_filter.mpr ⟨gv,h8⟩)
  have diff : z ≠ g w y := by intro e; subst z; omega
  have all : W = V := by
    apply Finset.eq_of_subset_of_card_le ws
    have h2 := Finset.card_le_card (Finset.insert_subset hz
      (Finset.singleton_subset_iff.mpr mem))
    rw [Finset.card_pair diff] at h2
    omega
  exact miss (all.symm ▸ gv)

private lemma low_pair (δ : Aut 7 49) (hs : Strong δ) (q : Fin 7)
    (m : Fin 7 → Fin 7) (mq : m q ≠ q)
    (d : Finset (Fin 7) → ℕ)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (move : ∀ X, d X ≤ 1 + d (X.image m))
    (cost : ∀ (w : List (Fin 49)) X, d X ≤ w.length + d (X.image (act δ w)))
    (realize : ∀ X, ∃ w : List (Fin 49), w.length = d X ∧ ∀ p ∈ X, act δ w p ≠ q)
    (inj : ∀ x y, m x ≠ q → m x = m y → x = y)
    (S : Finset (Fin 7)) (eq : S = Finset.univ.image m) (cs : S.card = 4)
    (qs : q ∈ S) (slow : 12 ≤ d S) (small : d {q,m q} ≤ 2) : False := by
  let P : Finset (Fin 7) := {q,m q}
  let g := fun (w : List (Fin 49)) x => m (act δ w x)
  have pair (X : Finset (Fin 7)) (cx : X.card ≤ 2) : d X ≤ 3 := by
    by_contra! h
    have a := move X
    rw [pair_return q m d zero move X cx (by omega) mq] at a
    omega
  have triple (X : Finset (Fin 7)) (cx : X.card ≤ 3) : d X ≤ 9 := by
    by_cases h : X.card ≤ 2
    · exact (pair _ h).trans (by decide)
    obtain ⟨v,_,hv⟩ := realize X
    obtain ⟨w,l,out⟩ := avoid_or_compress (r := 3) (by decide) δ q X
      (by omega) ⟨v,hv⟩
    have a := cost w X
    rcases out with hq | c
    · rw [(zero _).2 hq] at a
      omega
    · have := pair (X.image (act δ w)) (by omega)
      omega
  have lower (w : List (Fin 49)) (X : Finset (Fin 7)) :
      d X ≤ w.length + 1 + d (X.image (g w)) := by
    have a := cost w X
    have b := move (X.image (act δ w))
    rw [Finset.image_image] at b
    change d (X.image (act δ w)) ≤ 1 + d (X.image (g w)) at b
    omega
  have into (w : List (Fin 49)) (X : Finset (Fin 7)) : X.image (g w) ⊆ S := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    rw [eq]
    exact Finset.mem_image_of_mem m (Finset.mem_univ _)
  have large (X : Finset (Fin 7)) (h : 10 ≤ d X) : 4 ≤ X.card := by
    by_contra! c
    have := triple X (by omega)
    omega
  have perm (w : List (Fin 49)) (l : w.length ≤ 1) : S.image (g w) = S :=
    Finset.eq_of_subset_of_card_le (into w S) (cs.le.trans
      (large _ (by have := lower w S; omega)))
  have onS (w : List (Fin 49)) (l : w.length ≤ 1) :
      Set.InjOn (g w) (S : Set (Fin 7)) :=
    Finset.card_image_iff.mp (by rw [perm w l])
  have perm0 : S.image m = S := perm [] (by decide)
  obtain ⟨y,hy,my⟩ := Finset.mem_image.mp (perm0.symm ▸ qs : q ∈ S.image m)
  have yq : y ≠ q := by intro h; subst y; contradiction
  let B : Finset (Fin 7) := {q,y}
  have cb : B.card = 2 := Finset.card_pair yq.symm
  have bs : B ⊆ S := Finset.insert_subset qs (Finset.singleton_subset_iff.mpr hy)
  have qb : q ∈ B := Finset.mem_insert_self _ _
  have yb : y ∈ B := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have nq (t : Fin 7) (ht : t ∈ S) (ty : t ≠ y) : m t ≠ q :=
    fun h => ty (onS [] (by decide) ht hy (h.trans my.symm))
  -- A strong machine has a letter leaving S minus B.
  have cv : (S \ B).card = 2 := by rw [Finset.card_sdiff_of_subset bs,cs,cb]
  have easy : d B ≤ 2 := by
    by_contra! hb
    obtain ⟨x,hx,a,ha⟩ := exit_point δ hs q (S \ B)
      (Finset.card_pos.mp (by omega)) (fun h => (Finset.mem_sdiff.mp h).2 qb)
    obtain ⟨xs,xb⟩ := Finset.mem_sdiff.mp hx
    have h : B.image (g [a]) = P := by
      have c := cost [a] B
      rw [List.length_singleton] at c
      have e := pair_return q m d zero move (B.image (act δ [a]))
        (Finset.card_image_le.trans cb.le) (by omega) mq
      rw [Finset.image_image] at e
      exact e
    have nm : g [a] x ∉ P := by
      intro hp
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (h.symm ▸ hp : g [a] x ∈ B.image (g [a]))
      exact xb (onS [a] (by simp) (bs ht) xs he ▸ ht)
    have xq : m (δ x a) ≠ q := fun e => nm (Finset.mem_insert.mpr (.inl e))
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp
      (perm0.symm ▸ (into [a] S (Finset.mem_image_of_mem _ xs)) : m (δ x a) ∈ S.image m)
    have tx := inj _ _ xq e.symm
    apply ha
    refine Finset.mem_sdiff.mpr ⟨tx.symm ▸ ht,fun bad => ?_⟩
    rcases Finset.mem_insert.mp bad with hxq | hxy
    · exact nm (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg m hxq)))
    · exact xq ((congrArg m (Finset.mem_singleton.mp hxy)).trans my)
  -- An avoiding word for B singles out a unique z in S outside B.
  obtain ⟨w,l,hw⟩ := realize B
  have iw : Set.InjOn (act δ w) (S : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    exact cs.le.trans (large _ (by have := cost w S; omega))
  have keep (T : Finset (Fin 7)) (h : 0 < d T) : q ∈ T := by
    by_contra n
    exact h.ne' ((zero _).2 n)
  obtain ⟨z,hz,wz⟩ := Finset.mem_image.mp (keep (S.image (act δ w))
    (by have := cost w S; omega))
  have zb : z ∉ B := fun h => hw z h wz
  let C := insert z B
  have cc : C.card = 3 := by rw [show C = insert z B from rfl,
    Finset.card_insert_of_notMem zb,cb]
  have sub : C ⊆ S := Finset.insert_subset hz bs
  have core (T : Finset (Fin 7)) (ts : T ⊆ S) (h : 3 ≤ d T) : C ⊆ T := by
    have qT := keep T (by omega)
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp (keep (T.image m) (by have := move T; omega))
    obtain ⟨s,hs',es⟩ := Finset.mem_image.mp (keep (T.image (act δ w)) (by
      have := cost w T; omega))
    have ty : t = y := onS [] (by decide) (ts ht) hy (et.trans my.symm)
    have sz : s = z := iw (ts hs') hz (es.trans wz.symm)
    exact Finset.insert_subset (sz ▸ hs') (Finset.insert_subset qT
      (Finset.singleton_subset_iff.mpr (ty ▸ ht)))
  -- Compress S once, then return to its range. This proves d(C) ≥ 5.
  obtain ⟨v,_,hv⟩ := realize S
  obtain ⟨u,lu,hu⟩ := avoid_or_compress (r := 4) (by decide) δ q S cs ⟨v,hv⟩
  have big : 5 ≤ d C := by
    rcases hu with out | c
    · have a := cost u S
      rw [(zero _).2 out] at a
      omega
    · have a := lower u S
      have h : C = S.image (g u) := by
        apply Finset.eq_of_subset_of_card_le (core _ (into u S) (by omega))
        have b : (S.image (g u)).card ≤ (S.image (act δ u)).card := by
          rw [show S.image (g u) = (S.image (act δ u)).image m from
            (Finset.image_image).symm]
          exact Finset.card_image_le
        omega
      rw [h]
      omega
  have inv (v : List (Fin 49)) (lv : v.length ≤ 1) : C.image (g v) = C := by
    symm
    exact Finset.eq_of_subset_of_card_le (core _ (into v C)
      (by have := lower v C; omega)) Finset.card_image_le
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show (S \ C).card = 1 by
    rw [Finset.card_sdiff_of_subset sub,cs,cc])
  obtain ⟨rs,rc⟩ := Finset.mem_sdiff.mp (show r ∈ S \ C by simp [hr])
  have fixed (v : List (Fin 49)) (lv : v.length ≤ 1) : g v r = r := by
    apply Finset.mem_singleton.mp
    rw [← hr]
    refine Finset.mem_sdiff.mpr ⟨into v S (Finset.mem_image_of_mem _ rs),fun h => ?_⟩
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp (show g v r ∈ C.image (g v) by rwa [inv v lv])
    exact rc (onS v lv (sub ht) rs e ▸ ht)
  have rq : r ≠ q := fun e => rc (e.symm ▸ Finset.mem_insert_of_mem qb)
  have mr : m r = r := fixed [] (by decide)
  obtain ⟨_,ha,a,hn⟩ := exit_point δ hs q {r} (Finset.singleton_nonempty _)
    (by simpa using rq.symm)
  rw [Finset.mem_singleton] at ha
  subst_vars
  exact hn (Finset.mem_singleton.mpr (inj _ _ (fun h => rq ((fixed [a] (by simp)).symm.trans h))
    ((fixed [a] (by simp)).trans mr.symm)))

-- Every remaining cost occurs. Missing any one of the points in L
-- already costs at most i, so the larger costs have to fit above L.
private lemma packing (d : Finset (Fin 7) → ℕ)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (levels : ∀ k, k ≤ 13 → ∃ S, d S = k) (i : ℕ) :
    13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card) := by
  let L := Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i
  let B := (Finset.univ \ L).powerset
  have sub : Finset.range (13-i) ⊆ B.image (fun U => d (U ∪ L) - (i+1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨S,hS⟩ := levels (i+1+k) (by omega)
    have inS : L ⊆ S := by
      intro x hx
      by_contra hn
      have h := mono S (Finset.univ.erase x) (Finset.subset_erase.mpr ⟨Finset.subset_univ _,hn⟩)
      have h' := (Finset.mem_filter.mp hx).2
      omega
    refine Finset.mem_image.mpr ⟨S \ L,Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)),?_⟩
    rw [Finset.sdiff_union_of_subset inS,hS]
    omega
  have h := (Finset.card_le_card sub).trans (show
    (B.image (fun U => d (U ∪ L) - (i+1))).card ≤ B.card from Finset.card_image_le)
  unfold B at h
  rw [Finset.card_range,Finset.card_powerset,Finset.card_sdiff_of_subset
    (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at h
  exact h

private lemma distance_data (δ : Aut 7 49) (q : Fin 7)
    (av : ∃ w : List (Fin 49), ∀ x, act δ w x ≠ q) :
    ∃ d : Finset (Fin 7) → ℕ,
      (∀ X Y, X ⊆ Y → d X ≤ d Y) ∧
      (∀ X, d X = 0 ↔ q ∉ X) ∧
      (∀ (w : List (Fin 49)) X, d X ≤ w.length + d (X.image (act δ w))) ∧
      (∀ X, ∃ w : List (Fin 49), w.length = d X ∧ ∀ p ∈ X, act δ w p ≠ q) ∧
      (∀ X, 0 < d X → ∃ a, d X = 1 + d (X.image (fun p => δ p a))) := by
  classical
  have ex (X : Finset (Fin 7)) : ∃ k : ℕ, ∃ w : List (Fin 49),
      w.length = k ∧ ∀ p ∈ X, act δ w p ≠ q := by
    obtain ⟨u,h⟩ := av
    exact ⟨_,u,rfl,fun p _ => h p⟩
  let d := fun X => Nat.find (ex X)
  have realize (X) : ∃ w : List (Fin 49), w.length = d X ∧ ∀ p ∈ X, act δ w p ≠ q :=
    Nat.find_spec (ex X)
  have shortest (X) (w : List (Fin 49)) (h : ∀ p ∈ X, act δ w p ≠ q) :
      d X ≤ w.length := Nat.find_min' (ex X) ⟨w,rfl,h⟩
  have cost (w : List (Fin 49)) (X) : d X ≤ w.length + d (X.image (act δ w)) := by
    obtain ⟨v,l,hv⟩ := realize (X.image (act δ w))
    rw [← l,← List.length_append]
    apply shortest
    intro p hp
    rw [act_append]
    exact hv _ (Finset.mem_image_of_mem _ hp)
  refine ⟨d,?_,?_,cost,realize,?_⟩
  · intro X Y h
    obtain ⟨w,l,hw⟩ := realize Y
    exact (shortest X w (fun p hp => hw p (h hp))).trans l.le
  · intro X
    constructor
    · intro h hx
      obtain ⟨w,l,hw⟩ := realize X
      have e : w = [] := List.length_eq_zero_iff.mp (l.trans h)
      subst w
      exact hw q hx rfl
    · intro h
      exact Nat.eq_zero_of_le_zero (shortest X [] (fun p hp he =>
        h ((show p = q from he) ▸ hp)))
  · intro X pos
    obtain ⟨w,l,hw⟩ := realize X
    cases w with
    | nil => simp at l; omega
    | cons a w =>
      refine ⟨a,le_antisymm (cost [a] X) ?_⟩
      have h : d (X.image (fun p => δ p a)) ≤ w.length := by
        apply shortest
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact hw p hp
      rw [List.length_cons] at l
      omega

-- The pair deadline can be applied to the full distance, before capping it.
private lemma pair_bound (δ : Aut 7 49) (q : Fin 7)
    (d : Finset (Fin 7) → ℕ)
    (mono : ∀ X Y, X ⊆ Y → d X ≤ d Y)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (desc : ∀ X, 0 < d X → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (A : Finset (Fin 7)) (qa : q ∈ A) (ha : d A ≤ 1)
    (P : Finset (Fin 7)) (cp : P.card ≤ 2) : d P ≤ 8 - A.card := by
  let D := fun i => Finset.univ.filter (fun X => d X ≤ i)
  have mem (X) (i) : X ∈ D i ↔ d X ≤ i := by simp [D]
  have growth (i : ℕ) (S : Finset (Fin 7)) (h : i < d S) :
      ∃ T, d T = i+1 ∧ T.card ≤ S.card := by
    generalize e : d S = k
    induction k generalizing S with
    | zero => omega
    | succ k ih =>
      by_cases hi : k = i
      · exact ⟨S,by omega,le_rfl⟩
      obtain ⟨a,ha'⟩ := desc S (by omega)
      obtain ⟨T,ht,c⟩ := ih (S.image (fun p => δ p a)) (by omega) (by omega)
      exact ⟨T,ht,c.trans Finset.card_image_le⟩
  apply (mem _ _).1
  refine pair_deadline q D ?_ ?_ ?_ ?_ A ((mem _ _).2 ha) qa P cp
  · intro X
    rw [mem,Nat.le_zero,zero]
  · intro i j le X hX
    exact (mem _ _).2 (((mem _ _).1 hX).trans le)
  · intro i X hx Y hy
    exact (mem _ _).2 ((mono _ _ hy).trans ((mem _ _).1 hx))
  · intro i X hx
    obtain ⟨T,ht,c⟩ := growth i X (lt_of_not_ge fun h => hx ((mem _ _).2 h))
    exact ⟨T,(mem _ _).2 ht.le,fun h => by have := (mem _ _).1 h; omega,c⟩

-- The excluded case needs only one rank condition, and avoidability
-- of the chosen target suffices in place of synchronization.
lemma largeFibre (δ : Aut 7 49) (hs : Strong δ) (q : Fin 7)
    (avoid : ∃ w : List (Fin 49), ∀ p, act δ w p ≠ q)
    (a : Fin 49) (ha : δ q a ≠ q)
    (rk : 4 ≤ (Finset.univ.image (fun p => δ p a)).card)
    (few : (Finset.univ.filter (fun p => δ p a ≠ q)).card ≤ 3) :
    ∃ w : List (Fin 49), w.length ≤ 12 ∧ ∀ p, act δ w p ≠ q := by
  classical
  by_contra no
  obtain ⟨d,mono,zero,cost,realize,desc⟩ := distance_data δ q avoid
  have long : 13 ≤ d Finset.univ := by
    by_contra! h
    obtain ⟨w,hw,av⟩ := realize Finset.univ
    exact no ⟨w,by omega,fun p => av p (Finset.mem_univ _)⟩
  let f := fun (a : Fin 49) p => δ p a
  let A := fun a => Finset.univ.filter fun p => f a p ≠ q
  have move (a) (X) : d X ≤ 1 + d (X.image (f a)) := cost [a] X
  have hard (a) : 12 ≤ d (Finset.univ.image (f a)) := by
    have := move a Finset.univ
    omega
  have full (a) : q ∈ Finset.univ.image (f a) := by
    by_contra h
    have := (zero _).2 h
    have := hard a
    omega
  have cheap (a) : d (A a) ≤ 1 := by
    have h := move a (A a)
    have e : d ((A a).image (f a)) = 0 := by
      apply (zero _).2
      intro hq
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2 e
    omega
  have mem (a) (ha : f a q ≠ q) : q ∈ A a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have lo : 3 ≤ (A a).card := room (f a) q rk
  have three : (A a).card = 3 := le_antisymm few lo
  obtain ⟨cs,inj⟩ := small_fibre q (f a) rk three (full a)
  by_cases high : 3 ≤ d {q,f a q}
  · have bound := pair_bound δ q d mono zero desc (A a) (mem a ha) (cheap a)
      {q,f a q} (Finset.card_pair ha.symm).le
    exact high_pair δ hs q (f a) ha d mono zero (move a) cost inj
      _ rfl cs (full a) (hard a) high (by omega)
  · exact low_pair δ hs q (f a) ha d zero (move a) cost realize inj
      _ rfl cs (full a) (hard a) (by omega)

def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      4 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 4) →
    (∀ X, X.card ≤ 3 → d X ≤ 10) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False

def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      4 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 5) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False

def H3 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      4 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 6) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 2) →
    (∀ X, X.card ≤ 3 → d X ≤ 8) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 6) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False

theorem main : H1 → H2 → H3 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1.H3 := by
  classical
  intro h₁ h₂ h₃ δ hs hr rk q
  have avoid : ∃ w : List (Fin 49), ∀ p, act δ w p ≠ q := by
    obtain ⟨u,x,hx⟩ := hr
    obtain ⟨z,hz⟩ := exists_ne q
    obtain ⟨v,hv⟩ := hs x z
    refine ⟨u ++ v,fun p => ?_⟩
    rw [act_append,hx,hv]
    exact hz
  by_contra no
  obtain ⟨d,mono,zero,cost,realize,desc⟩ := distance_data δ q avoid
  have long : 13 ≤ d Finset.univ := by
    by_contra! h
    obtain ⟨w,hw,av⟩ := realize Finset.univ
    exact no ⟨w,by omega,fun p => av p (Finset.mem_univ _)⟩
  let f := fun (a : Fin 49) p => δ p a
  let A := fun a => Finset.univ.filter fun p => f a p ≠ q
  have move (a) (X) : d X ≤ 1 + d (X.image (f a)) := cost [a] X
  have cheap (a) : d (A a) ≤ 1 := by
    have h := move a (A a)
    have e : d ((A a).image (f a)) = 0 := by
      apply (zero _).2
      intro hq
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2 e
    omega
  have mem (a) (ha : f a q ≠ q) : q ∈ A a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  -- A mover cannot have four preimages of q.
  have four (a) (ha : f a q ≠ q) : 4 ≤ (A a).card := by
    by_contra! h
    exact no (largeFibre δ hs q avoid a ha (rk a) (Nat.le_of_lt_succ h))
  obtain ⟨x,hx⟩ := exists_ne q
  obtain ⟨_,hu,a,ha⟩ := exit_point δ hs x {q} (Finset.singleton_nonempty q) (by simp [hx])
  rw [Finset.mem_singleton] at hu
  rw [hu,Finset.mem_singleton] at ha
  let M := Finset.univ.filter fun a => f a q ≠ q
  obtain ⟨m,hm,best⟩ := Finset.exists_max_image M (fun a => (A a).card)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have mq := (Finset.mem_filter.mp hm).2
  let b := (A m).card
  have lo : 4 ≤ b := four m mq
  have hi : b ≤ 6 := by
    have sub : A m ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun h => by
        have := mono _ _ h
        have := cheap m
        omega⟩
    have c := Finset.card_lt_card sub
    rw [Finset.card_univ,Fintype.card_fin] at c
    exact Nat.le_of_lt_succ c
  -- Capping at 13 keeps the one-step inequalities, and all descents
  -- starting below the cap.
  let t := fun X => min 13 (d X)
  have top : t Finset.univ = 13 := min_eq_left long
  have tm (X Y) (h : X ⊆ Y) : t X ≤ t Y := min_le_min_left _ (mono X Y h)
  have tz (X) : t X = 0 ↔ q ∉ X := by
    rw [← zero]
    unfold t
    omega
  have pairs (X) (h : X.card ≤ 2) : t X ≤ 8 - b :=
    (min_le_right _ _).trans (pair_bound δ q d mono zero desc (A m) (mem m mq) (cheap m) X h)
  have triples (X) (h : X.card ≤ 3) : t X ≤ 14 - b := by
    by_cases c : X.card ≤ 2
    · have := pairs X c; omega
    obtain ⟨u,_,hu⟩ := realize X
    obtain ⟨w,l,out⟩ := avoid_or_compress (r := 3) (by decide) δ q X
      (by omega) ⟨u,hu⟩
    have hcost := cost w X
    rcases out with hq | comp
    · rw [(zero _).2 hq] at hcost
      unfold t
      omega
    · have := pairs (X.image (act δ w)) (by omega)
      unfold t at *
      omega
  let ok := fun (r : ℕ) (g : Fin 7 → Fin 7) =>
    4 ≤ (Finset.univ.image g).card ∧
    (g q ≠ q → (Finset.univ.filter fun p => g p ≠ q).card ∈ Finset.Icc 4 r) ∧
    ∀ X, t X ≤ 1 + t (X.image g)
  have valid (a) : ok b (f a) := by
    refine ⟨rk a,fun h => Finset.mem_Icc.mpr ⟨four a h,
      best a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩,fun X => ?_⟩
    have := move a X
    unfold t
    omega
  have witness : ∃ g, ok b g ∧ g q ≠ q ∧ (Finset.univ.filter fun p => g p ≠ q).card = b :=
    ⟨f m,valid m,mq,rfl⟩
  have drop (X) (pos : 0 < t X) (small : t X < 13) :
      ∃ g, ok b g ∧ t X = 1 + t (X.image g) := by
    unfold t at pos small
    obtain ⟨a,h⟩ := desc X (by omega)
    change d X = 1 + d (X.image (f a)) at h
    refine ⟨f a,valid a,?_⟩
    unfold t
    omega
  have cuts (r : Fin 7) (C : Finset (Fin 7 × Fin 7)) (hc : C.Nonempty) (nr : (r,r) ∉ C) :
      ∃ p ∈ C, ∃ g, ok b g ∧ (g p.1,g p.2) ∉ C := by
    by_contra! closed
    have inv (w : List (Fin 49)) (p : Fin 7 × Fin 7) (hp : p ∈ C) :
        (act δ w p.1,act δ w p.2) ∈ C := by
      induction w generalizing p with
      | nil => exact hp
      | cons a w ih => exact ih _ (closed p hp (f a) (valid a))
    obtain ⟨p,hp⟩ := hc
    obtain ⟨u,z,hz⟩ := hr
    obtain ⟨v,hv⟩ := hs z r
    apply nr
    have h := inv (u ++ v) p hp
    rwa [act_append,act_append,hz,hz,hv] at h
  have levels (k) (hk : k ≤ 13) : ∃ X, t X = k := by
    have down (X) (h : k ≤ d X) : ∃ T, d T = k := by
      generalize he : d X = n
      induction n generalizing X with
      | zero => exact ⟨X,by omega⟩
      | succ n ih =>
        by_cases same : n+1 = k
        · exact ⟨X,by omega⟩
        obtain ⟨a,ha⟩ := desc X (by omega)
        exact ih (X.image (fun p => δ p a)) (by omega) (by omega)
    obtain ⟨X,h⟩ := down Finset.univ (hk.trans long)
    exact ⟨X,(min_eq_right (h.trans_le hk)).trans h⟩
  have count := packing t tm levels
  have split : b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases split with e | e | e
  · rw [e] at pairs triples witness drop cuts
    exact h₁ q t top tm tz pairs triples count witness drop cuts
  · rw [e] at pairs triples witness drop cuts
    exact h₂ q t top tm tz pairs triples count witness drop cuts
  · rw [e] at pairs triples witness drop cuts
    exact h₃ q t top tm tz pairs triples count witness drop cuts

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1
