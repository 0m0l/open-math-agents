import OMAStatements.S_mo_263763
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_263763 Finset

namespace OMA.P263763

lemma sumFin_eq : ∀ (n : ℕ) (f : Fin n → ℚ), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n+1, f => by rw [sumFin, sumFin_eq n, Fin.sum_univ_castSucc]

lemma countFin_zero_iff : ∀ (n : ℕ) (p : Fin n → Bool), countFin n p = 0 ↔ ∀ i, p i = false
  | 0, p => by simp [countFin]
  | n+1, p => by
    rw [countFin, Nat.add_eq_zero_iff, countFin_zero_iff n, Fin.forall_fin_succ']
    cases p (Fin.last n) <;> simp

lemma countFin_sum : ∀ (n : ℕ) (p : Fin n → Bool), countFin n p = ∑ i, if p i = true then 1 else 0
  | 0, p => by simp [countFin]
  | n+1, p => by rw [countFin, countFin_sum n, Fin.sum_univ_castSucc]

lemma countFin_card (n : ℕ) (p : Fin n → Bool) :
    countFin n p = (univ.filter fun i => p i = true).card := by
  rw [countFin_sum, Finset.card_filter]

lemma dot_eq {d : ℕ} (u v : Fin d → ℚ) : dot u v = dotProduct u v := by
  rw [dot, sumFin_eq]; rfl

lemma reflVec_eq {d : ℕ} (a v : Fin d → ℚ) :
    reflVec a v = v - ((2 * dotProduct v a) / dotProduct a a) • a := by
  funext k; simp [reflVec, dot_eq]

lemma reflVec_add {d : ℕ} (a u v : Fin d → ℚ) : reflVec a (u + v) = reflVec a u + reflVec a v := by
  rw [reflVec_eq, reflVec_eq, reflVec_eq, add_dotProduct]
  funext k; simp; ring

lemma reflVec_smul {d : ℕ} (a v : Fin d → ℚ) (c : ℚ) : reflVec a (c • v) = c • reflVec a v := by
  rw [reflVec_eq, reflVec_eq, smul_dotProduct]
  funext k; simp; ring

def reflL {d : ℕ} (a : Fin d → ℚ) : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun := reflVec a
  map_add' := reflVec_add a
  map_smul' c v := reflVec_smul a v c

lemma reflVec_dot {d : ℕ} (a u v : Fin d → ℚ) (ha : dotProduct a a ≠ 0) :
    dotProduct (reflVec a u) (reflVec a v) = dotProduct u v := by
  rw [reflVec_eq, reflVec_eq]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm a v]
  field_simp
  ring

lemma reflVec_invol {d : ℕ} (a v : Fin d → ℚ) (ha : dotProduct a a ≠ 0) :
    reflVec a (reflVec a v) = v := by
  rw [reflVec_eq, reflVec_eq]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  funext k
  simp
  field_simp
  ring

lemma reflVec_self {d : ℕ} (a : Fin d → ℚ) (ha : dotProduct a a ≠ 0) :
    reflVec a a = -a := by
  rw [reflVec_eq]
  funext k
  simp
  field_simp
  ring

lemma reflVec_conj {d : ℕ} (L : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (hL : ∀ x y, dotProduct (L x) (L y) = dotProduct x y) (a x : Fin d → ℚ) :
    reflVec (L a) (L x) = L (reflVec a x) := by
  rw [reflVec_eq, reflVec_eq, hL, hL, map_sub, map_smul]

section
variable {d m r : ℕ} (R : RootSystem d m r)

def sr (i : Fin r) : Fin d → ℚ := R.root (R.simple i)

lemma sr_ne (i : Fin r) : dotProduct (sr R i) (sr R i) ≠ 0 := by
  have := R.root_ne_zero (R.simple i); rw [dot_eq] at this; exact this

def evalL : List (Fin r) → (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)
  | [] => LinearMap.id
  | i :: l => (reflL (sr R i)).comp (evalL l)

lemma evalL_apply : ∀ (l : List (Fin r)) (v : Fin d → ℚ), evalL R l v = evalWord R l v
  | [], v => rfl
  | i :: l, v => by
    show reflVec (sr R i) (evalL R l v) = reflVec (R.root (R.simple i)) (evalWord R l v)
    rw [evalL_apply l v]; rfl

lemma evalWord_cons (i : Fin r) (l : List (Fin r)) (v : Fin d → ℚ) :
    evalWord R (i :: l) v = reflVec (sr R i) (evalWord R l v) := rfl

lemma evalWord_append : ∀ (l1 l2 : List (Fin r)) (v : Fin d → ℚ),
    evalWord R (l1 ++ l2) v = evalWord R l1 (evalWord R l2 v)
  | [], l2, v => rfl
  | i :: l1, l2, v => by
    rw [List.cons_append, evalWord_cons, evalWord_append l1 l2 v, evalWord_cons]

lemma evalWord_dot : ∀ (l : List (Fin r)) (x y : Fin d → ℚ),
    dotProduct (evalWord R l x) (evalWord R l y) = dotProduct x y
  | [], x, y => rfl
  | i :: l, x, y => by
    rw [evalWord_cons, evalWord_cons, reflVec_dot _ _ _ (sr_ne R i), evalWord_dot l]

lemma evalWord_rev : ∀ (l : List (Fin r)) (v : Fin d → ℚ),
    evalWord R l.reverse (evalWord R l v) = v
  | [], v => rfl
  | i :: l, v => by
    rw [List.reverse_cons, evalWord_append, evalWord_cons]
    show evalWord R l.reverse (reflVec (sr R i) (reflVec (sr R i) (evalWord R l v))) = v
    rw [reflVec_invol _ _ (sr_ne R i), evalWord_rev l]

lemma evalWord_rev' (l : List (Fin r)) (v : Fin d → ℚ) :
    evalWord R l (evalWord R l.reverse v) = v := by
  have := evalWord_rev R l.reverse v
  rwa [List.reverse_reverse] at this

lemma evalWord_neg (l : List (Fin r)) (v : Fin d → ℚ) :
    evalWord R l (-v) = -evalWord R l v := by
  rw [← evalL_apply, ← evalL_apply, map_neg]

lemma maps_root : ∀ (l : List (Fin r)) (α : Fin m), ∃ β, R.root β = evalWord R l (R.root α)
  | [], α => ⟨α, rfl⟩
  | i :: l, α => by
    obtain ⟨β, hβ⟩ := maps_root l α
    obtain ⟨γ, hγ⟩ := R.refl_closed i β
    exact ⟨γ, by rw [hγ, hβ]; rfl⟩

open Classical in
noncomputable def img (f : (Fin d → ℚ) → (Fin d → ℚ)) (α : Fin m) : Fin m :=
  if h : ∃ β, R.root β = f (R.root α) then h.choose else α

lemma img_spec (f : (Fin d → ℚ) → (Fin d → ℚ)) (α : Fin m)
    (h : ∃ β, R.root β = f (R.root α)) : R.root (img R f α) = f (R.root α) := by
  unfold img; rw [dif_pos h]; exact h.choose_spec

lemma img_eq (f : (Fin d → ℚ) → (Fin d → ℚ)) (α β : Fin m)
    (h : R.root β = f (R.root α)) : img R f α = β :=
  R.root_inj _ _ (by rw [img_spec R f α ⟨β, h⟩, h])

lemma img_word (l : List (Fin r)) (α : Fin m) :
    R.root (img R (evalWord R l) α) = evalWord R l (R.root α) :=
  img_spec R _ α (maps_root R l α)

def pos (α : Fin m) : Prop := ∀ i, 0 ≤ R.coord α i

instance (α : Fin m) : Decidable (pos R α) := by unfold pos; infer_instance

lemma isPos_iff (α : Fin m) : isPos R α = true ↔ pos R α := by
  unfold isPos pos
  rw [beq_iff_eq, countFin_zero_iff]
  simp

lemma root_expand (α : Fin m) (k : Fin d) :
    R.root α k = ∑ i, (R.coord α i : ℚ) * sr R i k := by
  rw [R.root_eq_coord, sumFin_eq]; rfl

lemma coord_unique (α : Fin m) (c : Fin r → ℚ)
    (h : ∀ k, R.root α k = ∑ i, c i * sr R i k) : ∀ i, (R.coord α i : ℚ) = c i := by
  have := R.simple_lin_indep (fun i => (R.coord α i : ℚ) - c i) (by
    intro k
    rw [sumFin_eq]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h1 := root_expand R α k
    have h2 := h k
    unfold sr at h1 h2
    linarith)
  intro i; have := this i; linarith

lemma coord_simple (j i : Fin r) : R.coord (R.simple j) i = if i = j then 1 else 0 := by
  have := coord_unique R (R.simple j) (fun i => if i = j then 1 else 0) (by
    intro k; simp [ite_mul, Finset.sum_ite_eq']; rfl) i
  split_ifs at this ⊢ <;> exact_mod_cast this

lemma coord_refl (i : Fin r) (α β : Fin m) (h : R.root β = reflVec (sr R i) (R.root α)) :
    ∀ j, j ≠ i → R.coord β j = R.coord α j := by
  intro j hj
  have := coord_unique R β
    (fun j => (R.coord α j : ℚ) - if j = i then 2 * dot (R.root α) (sr R i) / dot (sr R i) (sr R i) else 0)
    (by
      intro k
      rw [h]
      simp only [reflVec]
      rw [root_expand R α k]
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq'])
  have h2 := this j
  rw [if_neg hj, sub_zero] at h2
  exact_mod_cast h2

lemma coord_neg (α β : Fin m) (h : R.root β = -R.root α) : ∀ i, R.coord β i = -R.coord α i := by
  intro i
  have := coord_unique R β (fun i => -(R.coord α i : ℚ)) (by
    intro k; rw [h]; simp [root_expand R α k, neg_mul, Finset.sum_neg_distrib]) i
  exact_mod_cast this

lemma coord_ne_zero (α : Fin m) : ¬ ∀ i, R.coord α i = 0 := by
  intro h
  apply R.root_ne_zero α
  have : R.root α = 0 := by
    funext k; rw [root_expand]; simp [h]
  rw [this, dot_eq]; simp

lemma not_pos_iff (α : Fin m) : ¬ pos R α ↔ ∀ i, R.coord α i ≤ 0 := by
  constructor
  · intro h
    rcases R.coord_sign α with h1 | h1
    · exact absurd h1 h
    · exact h1
  · intro h hp
    exact coord_ne_zero R α (fun i => le_antisymm (h i) (hp i))

lemma pos_neg (α β : Fin m) (h : R.root β = -R.root α) : pos R β ↔ ¬ pos R α := by
  rw [not_pos_iff]
  unfold pos
  simp only [coord_neg R α β h, Left.nonneg_neg_iff]

lemma negIdx_ex (α : Fin m) : ∃ β, R.root β = -R.root α := by
  obtain ⟨β, hβ⟩ := R.neg_closed α
  exact ⟨β, funext hβ⟩

lemma F4 (i : Fin r) (α β : Fin m) (hα : pos R α) (hne : α ≠ R.simple i)
    (h : R.root β = reflVec (sr R i) (R.root α)) : pos R β := by
  by_contra hb
  rw [not_pos_iff] at hb
  have : ∃ j, j ≠ i ∧ R.coord α j ≠ 0 := by
    by_contra hc
    push Not at hc
    rcases R.reduced_simple α i hc with h1 | h1
    · apply hne
      apply R.root_inj
      funext k
      rw [root_expand]
      have : ∀ j, (R.coord α j : ℚ) = if j = i then 1 else 0 := by
        intro j; by_cases hj : j = i
        · subst hj; simp [h1]
        · simp [hj, hc j hj]
      simp [this, ite_mul, Finset.sum_ite_eq']; rfl
    · have := hα i; omega
  obtain ⟨j, hj, hc⟩ := this
  have h1 := coord_refl R i α β h j hj
  have h2 := hb j
  have h3 := hα j
  omega

noncomputable def nlen (f : (Fin d → ℚ) → (Fin d → ℚ)) : ℕ :=
  (univ.filter fun α => pos R α ∧ ¬ pos R (img R f α)).card

lemma vecEq_iff (u v : Fin d → ℚ) : vecEq d u v = true ↔ u = v := by
  unfold vecEq
  rw [beq_iff_eq, countFin_zero_iff]
  simp [funext_iff]

lemma weylLength_eq (w : WeylElem R) : weylLength R w = nlen R w.1 := by
  obtain ⟨l, hl⟩ := w.2
  unfold weylLength nlen
  rw [countFin_card]
  congr 1
  ext α
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, isPos_iff]
  apply and_congr_right
  intro _
  rw [beq_iff_eq, countFin_zero_iff]
  have hi : R.root (img R w.1 α) = w.1 (R.root α) := by rw [hl]; exact img_word R l α
  constructor
  · intro h hp
    have := h (img R w.1 α)
    simp [vecEq_iff, hi] at this
    have h2 := (isPos_iff R _).mpr hp
    rw [h2] at this
    exact Bool.noConfusion this
  · intro h β
    simp only [Bool.and_eq_false_iff]
    by_cases hb : R.root β = w.1 (R.root α)
    · right
      rw [img_eq R _ α β hb] at h
      rw [Bool.eq_false_iff]; intro hh; rw [isPos_iff] at hh; exact h hh
    · left; rw [Bool.eq_false_iff]; intro hh; rw [vecEq_iff] at hh; exact hb hh

lemma card_split {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (s : Fin n) :
    (univ.filter P).card = (univ.filter fun a => a ≠ s ∧ P a).card + if P s then 1 else 0 := by
  by_cases hs : P s
  · rw [if_pos hs]
    have : univ.filter P = insert s (univ.filter fun a => a ≠ s ∧ P a) := by
      ext a; by_cases ha : a = s <;> simp [ha, hs]
    rw [this, card_insert_of_notMem (by simp)]
  · rw [if_neg hs, add_zero]
    congr 1; ext a; by_cases ha : a = s <;> simp [ha, hs]


lemma refl_ex (j : Fin r) (α : Fin m) : ∃ β, R.root β = reflVec (sr R j) (R.root α) :=
  R.refl_closed j α

lemma sigma_invol (j : Fin r) (α : Fin m) :
    img R (reflVec (sr R j)) (img R (reflVec (sr R j)) α) = α := by
  apply img_eq
  rw [img_spec R _ α (refl_ex R j α), reflVec_invol _ _ (sr_ne R j)]

lemma img_snoc (l : List (Fin r)) (j : Fin r) (α : Fin m) :
    img R (evalWord R (l ++ [j])) α = img R (evalWord R l) (img R (reflVec (sr R j)) α) := by
  apply img_eq
  rw [img_word, img_spec R _ α (refl_ex R j α), evalWord_append]
  rfl

lemma simple_pos (j : Fin r) : pos R (R.simple j) := by
  intro i; rw [coord_simple]; split_ifs <;> norm_num

lemma L1 (l : List (Fin r)) (j : Fin r) :
    (pos R (img R (evalWord R l) (R.simple j)) →
      nlen R (evalWord R (l ++ [j])) = nlen R (evalWord R l) + 1) ∧
    (¬ pos R (img R (evalWord R l) (R.simple j)) →
      nlen R (evalWord R (l ++ [j])) + 1 = nlen R (evalWord R l)) := by
  have hσσ : ∀ α, img R (reflVec (sr R j)) (img R (reflVec (sr R j)) α) = α := sigma_invol R j
  have hw' : ∀ α, img R (evalWord R (l ++ [j])) α =
      img R (evalWord R l) (img R (reflVec (sr R j)) α) := img_snoc R l j
  have hσs : R.root (img R (reflVec (sr R j)) (R.simple j)) = -R.root (R.simple j) := by
    rw [img_spec R _ _ (refl_ex R j _)]; exact reflVec_self _ (sr_ne R j)
  have hspos := simple_pos R j
  have hσs_npos : ¬ pos R (img R (reflVec (sr R j)) (R.simple j)) :=
    fun h => (pos_neg R _ _ hσs).mp h hspos
  have hneg : R.root (img R (evalWord R l) (img R (reflVec (sr R j)) (R.simple j))) =
      -R.root (img R (evalWord R l) (R.simple j)) := by
    rw [img_word, img_word, hσs, evalWord_neg]
  have key : pos R (img R (evalWord R (l ++ [j])) (R.simple j)) ↔
      ¬ pos R (img R (evalWord R l) (R.simple j)) := by
    rw [hw']; exact pos_neg R _ _ hneg
  have hAB : (univ.filter fun a => a ≠ R.simple j ∧
        (pos R a ∧ ¬ pos R (img R (evalWord R (l ++ [j])) a))).card =
      (univ.filter fun a => a ≠ R.simple j ∧ (pos R a ∧ ¬ pos R (img R (evalWord R l) a))).card := by
    apply Finset.card_nbij' (img R (reflVec (sr R j))) (img R (reflVec (sr R j)))
    · intro a ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨?_, F4 R j a _ h2 h1 (img_spec R _ a (refl_ex R j a)), ?_⟩
      · intro e
        apply hσs_npos
        rw [← e, hσσ]; exact h2
      · rw [hw'] at h3; exact h3
    · intro a ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨?_, F4 R j a _ h2 h1 (img_spec R _ a (refl_ex R j a)), ?_⟩
      · intro e
        apply hσs_npos
        rw [← e, hσσ]; exact h2
      · rw [hw', hσσ]; exact h3
    · intro a _; exact hσσ a
    · intro a _; exact hσσ a
  unfold nlen
  rw [card_split _ (R.simple j), card_split (fun α => pos R α ∧ ¬ pos R (img R (evalWord R l) α)) (R.simple j), hAB]
  constructor
  · intro hp
    have : ¬ pos R (img R (evalWord R (l ++ [j])) (R.simple j)) := fun h => key.mp h hp
    simp [hspos, hp, this]
  · intro hp
    have : pos R (img R (evalWord R (l ++ [j])) (R.simple j)) := key.mpr hp
    simp [hspos, hp, this]

lemma exch : ∀ (l : List (Fin r)) (j : Fin r), ¬ pos R (img R (evalWord R l) (R.simple j)) →
    ∃ l' : List (Fin r), l'.length + 1 = l.length ∧ ∀ v, evalWord R l' v = evalWord R (l ++ [j]) v
  | [], j, h => by
    exfalso; apply h
    have : img R (evalWord R []) (R.simple j) = R.simple j := img_eq R _ _ _ rfl
    rw [this]; exact simple_pos R j
  | i :: l0, j, h => by
    by_cases hg : pos R (img R (evalWord R l0) (R.simple j))
    · have hγ : img R (evalWord R l0) (R.simple j) = R.simple i := by
        by_contra hne
        apply h
        apply F4 R i _ _ hg hne
        rw [img_word, img_word, evalWord_cons]
      refine ⟨l0, by simp, fun v => ?_⟩
      have hu : evalWord R l0 (sr R j) = sr R i := by
        have := img_word R l0 (R.simple j); rw [hγ] at this; exact this.symm
      have hc := reflVec_conj (evalL R l0)
        (fun x y => by rw [evalL_apply, evalL_apply, evalWord_dot]) (sr R j) (reflVec (sr R j) v)
      rw [evalL_apply, evalL_apply, evalL_apply, hu, reflVec_invol _ _ (sr_ne R j)] at hc
      rw [List.cons_append, evalWord_cons, evalWord_append]
      exact hc.symm
    · obtain ⟨l', hl', hv⟩ := exch l0 j hg
      refine ⟨i :: l', by simp; omega, fun v => ?_⟩
      rw [evalWord_cons, hv, List.cons_append, evalWord_cons]

lemma short (l : List (Fin r)) : ∃ l' : List (Fin r),
    (∀ v, evalWord R l' v = evalWord R l v) ∧ l'.length ≤ nlen R (evalWord R l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], fun v => rfl, by simp⟩
  | append_singleton l j ih =>
    obtain ⟨l1, h1, hlen⟩ := ih
    have hf : evalWord R l1 = evalWord R l := funext h1
    obtain ⟨hA, hB⟩ := L1 R l j
    by_cases hp : pos R (img R (evalWord R l) (R.simple j))
    · refine ⟨l1 ++ [j], fun v => by rw [evalWord_append, evalWord_append, h1], ?_⟩
      rw [hA hp]; simp; omega
    · have hp' := hp
      rw [← hf] at hp'
      obtain ⟨l', hl', hv⟩ := exch R l1 j hp'
      refine ⟨l', fun v => by rw [hv, evalWord_append, evalWord_append, h1], ?_⟩
      have := hB hp; omega

lemma nlen_zero (l : List (Fin r)) (h : nlen R (evalWord R l) = 0) : ∀ v, evalWord R l v = v := by
  obtain ⟨l', h1, h2⟩ := short R l
  rw [h] at h2
  have : l' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this
  intro v; rw [← h1]; rfl

lemma nlen_nil : nlen R (evalWord R ([] : List (Fin r))) = 0 := by
  unfold nlen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro α _ ⟨h1, h2⟩
  rw [img_eq R _ α α rfl] at h2
  exact h2 h1

def levi (J : Fin r → Bool) (α : Fin m) : Prop := ∀ i, J i = false → R.coord α i = 0

lemma isLeviRoot_iff (J : Fin r → Bool) (α : Fin m) : isLeviRoot R J α = true ↔ levi R J α := by
  unfold isLeviRoot levi
  rw [beq_iff_eq, countFin_zero_iff]
  apply forall_congr'
  intro i
  cases J i <;> simp

lemma WJ_coord (J : Fin r → Bool) : ∀ (l : List (Fin r)), (∀ i ∈ l, J i = true) →
    ∀ α β, R.root β = evalWord R l (R.root α) → ∀ i, J i = false → R.coord β i = R.coord α i
  | [], _, α, β, h, i, _ => by rw [R.root_inj _ _ h]
  | i0 :: l, hl, α, β, h, i, hi => by
    obtain ⟨γ, hγ⟩ := maps_root R l α
    have h1 := WJ_coord J l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) α γ hγ i hi
    have hne : i ≠ i0 := by
      intro e; subst e; rw [hl i (List.mem_cons_self ..)] at hi; exact Bool.noConfusion hi
    rw [coord_refl R i0 γ β (by rw [h, evalWord_cons, hγ]) i hne, h1]

lemma levi_img (J : Fin r → Bool) (l : List (Fin r)) (hl : ∀ i ∈ l, J i = true) (α : Fin m)
    (hα : levi R J α) : levi R J (img R (evalWord R l) α) := by
  intro i hi
  rw [WJ_coord R J l hl α _ (img_word R l α) i hi, hα i hi]

lemma levi_simple (J : Fin r → Bool) (j : Fin r) (hj : J j = true) : levi R J (R.simple j) := by
  intro i hi
  rw [coord_simple, if_neg]
  intro e; subst e; rw [hj] at hi; exact Bool.noConfusion hi

def LR (J : Fin r → Bool) (f : (Fin d → ℚ) → (Fin d → ℚ)) : Prop :=
  ∀ α, pos R α → levi R J α → ∃ β, R.root β = f (R.root α) ∧ pos R β

lemma LR_sign (J : Fin r → Bool) (lu : List (Fin r)) (hu : LR R J (evalWord R lu)) (α : Fin m)
    (hα : levi R J α) : pos R (img R (evalWord R lu) α) ↔ pos R α := by
  by_cases hp : pos R α
  · obtain ⟨β, hβ, hβp⟩ := hu α hp hα
    rw [img_eq R _ α β hβ]; exact iff_of_true hβp hp
  · obtain ⟨α', hα'⟩ := negIdx_ex R α
    have hp' : pos R α' := (pos_neg R α α' hα').mpr hp
    have hl' : levi R J α' := by
      intro i hi; rw [coord_neg R α α' hα' i, hα i hi]; rfl
    obtain ⟨β, hβ, hβp⟩ := hu α' hp' hl'
    have : R.root (img R (evalWord R lu) α) = -R.root β := by
      rw [img_word, hβ, hα', evalWord_neg, neg_neg]
    have := (pos_neg R β _ this)
    exact iff_of_false (fun h => this.mp h hβp) hp

lemma additive (J : Fin r → Bool) (lu : List (Fin r)) (hu : LR R J (evalWord R lu))
    (l : List (Fin r)) (hl : ∀ i ∈ l, J i = true) :
    nlen R (evalWord R (lu ++ l)) = nlen R (evalWord R lu) + nlen R (evalWord R l) := by
  induction l using List.reverseRecOn with
  | nil => simp [nlen_nil]
  | append_singleton l j ih =>
    have hl' : ∀ i ∈ l, J i = true := fun i hi => hl i (by simp [hi])
    have hj : J j = true := hl j (by simp)
    have e : lu ++ (l ++ [j]) = (lu ++ l) ++ [j] := by simp
    rw [e]
    obtain ⟨A1, B1⟩ := L1 R (lu ++ l) j
    obtain ⟨A2, B2⟩ := L1 R l j
    have hsign : pos R (img R (evalWord R (lu ++ l)) (R.simple j)) ↔
        pos R (img R (evalWord R l) (R.simple j)) := by
      have : img R (evalWord R (lu ++ l)) (R.simple j) =
          img R (evalWord R lu) (img R (evalWord R l) (R.simple j)) := by
        apply img_eq; rw [img_word, img_word, evalWord_append]
      rw [this]; exact LR_sign R J lu hu _ (levi_img R J l hl' _ (levi_simple R J j hj))
    have ih' := ih hl'
    by_cases hp : pos R (img R (evalWord R l) (R.simple j))
    · rw [A1 (hsign.mpr hp), A2 hp]; omega
    · have := B1 (fun h => hp (hsign.mp h)); have := B2 hp; omega

lemma SLP_LR (J : Fin r → Bool) (l : List (Fin r))
    (h : ∀ i, J i = true → pos R (img R (evalWord R l) (R.simple i))) : LR R J (evalWord R l) := by
  intro α hα hl
  refine ⟨img R (evalWord R l) α, img_word R l α, ?_⟩
  have hv : R.root α = ∑ i, (R.coord α i : ℚ) • sr R i := by
    funext k; rw [root_expand]; simp [Finset.sum_apply]
  have hb : ∀ i, evalWord R l (sr R i) = R.root (img R (evalWord R l) (R.simple i)) :=
    fun i => (img_word R l _).symm
  have h1 : ∀ k', R.root (img R (evalWord R l) α) k' = ∑ k, (∑ i, (R.coord α i : ℚ) *
      R.coord (img R (evalWord R l) (R.simple i)) k) * sr R k k' := by
    intro k'
    rw [img_word, hv, ← evalL_apply, map_sum]
    simp only [map_smul, evalL_apply, hb]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, root_expand R (img R (evalWord R l) (R.simple _)) k']
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _; ring
  have h2 := coord_unique R _ _ h1
  intro k
  have : (0 : ℚ) ≤ (R.coord (img R (evalWord R l) α) k : ℚ) := by
    rw [h2 k]
    apply Finset.sum_nonneg
    intro i _
    by_cases hJ : J i = true
    · exact mul_nonneg (by exact_mod_cast hα i) (by exact_mod_cast h i hJ k)
    · rw [hl i (by simpa using hJ)]; simp
  exact_mod_cast this

lemma conv (J : Fin r → Bool) (w : WeylElem R) : IsLeviRep R J w ↔ LR R J w.1 := by
  unfold IsLeviRep LR
  simp only [isPos_iff, isLeviRoot_iff]

lemma convS (J : Fin r → Bool) (w : WeylElem R) :
    SendsSimpleLeviPos R J w ↔ ∀ i, J i = true → pos R (img R w.1 (R.simple i)) := by
  obtain ⟨l, hl⟩ := w.2
  unfold SendsSimpleLeviPos
  constructor
  · intro h i hi
    obtain ⟨β, hβ, hp⟩ := h i hi
    rw [img_eq R _ _ β hβ]; exact (isPos_iff R β).mp hp
  · intro h i hi
    refine ⟨img R w.1 (R.simple i), by rw [hl]; exact img_word R l _, (isPos_iff R _).mpr (h i hi)⟩

theorem part1 (J : Fin r → Bool) :
      (∀ w : WeylElem R, IsLeviRep R J w ↔ SendsSimpleLeviPos R J w) ∧
      (∀ w : WeylElem R,
        (∃ u v : WeylElem R,
          IsLeviRep R J u ∧ InWeylLevi R J v ∧
          w.1 = weylComp u.1 v.1 ∧
          weylLength R w = weylLength R u + weylLength R v) ∧
        (∀ u1 u2 v1 v2 : WeylElem R,
          IsLeviRep R J u1 → InWeylLevi R J v1 →
          IsLeviRep R J u2 → InWeylLevi R J v2 →
          w.1 = weylComp u1.1 v1.1 → w.1 = weylComp u2.1 v2.1 →
          u1 = u2 ∧ v1 = v2)) := by
  have partA : ∀ w : WeylElem R, IsLeviRep R J w ↔ SendsSimpleLeviPos R J w := by
    intro w
    obtain ⟨l, hl⟩ := w.2
    constructor
    · intro h i hi
      obtain ⟨β, hβ, hp⟩ := h (R.simple i) ((isPos_iff R _).mpr (simple_pos R i))
        ((isLeviRoot_iff R J _).mpr (levi_simple R J i hi))
      exact ⟨β, hβ, hp⟩
    · intro h
      rw [conv, hl]
      rw [convS, hl] at h
      exact SLP_LR R J l h
  refine ⟨partA, fun w => ⟨?_, ?_⟩⟩
  · classical
    obtain ⟨lw, hlw⟩ := w.2
    have hP : ∃ k, ∃ lu lv : List (Fin r), (∀ i ∈ lv, J i = true) ∧
        (∀ v, evalWord R lu (evalWord R lv v) = w.1 v) ∧ nlen R (evalWord R lu) = k :=
      ⟨_, lw, [], by simp, fun v => by rw [hlw]; rfl, rfl⟩
    obtain ⟨lu, lv, hlv, hcomp, hk⟩ := Nat.find_spec hP
    have hS : ∀ i, J i = true → pos R (img R (evalWord R lu) (R.simple i)) := by
      intro i hi
      by_contra hn
      have h1 := (L1 R lu i).2 hn
      have h2 := Nat.find_min' hP ⟨lu ++ [i], i :: lv, by
        intro k hk
        rcases List.mem_cons.mp hk with e | e
        · rw [e]; exact hi
        · exact hlv k e, fun v => by
          rw [evalWord_append, evalWord_cons]
          show evalWord R lu (reflVec (sr R i) (reflVec (sr R i) _)) = _
          rw [reflVec_invol _ _ (sr_ne R i), hcomp], rfl⟩
      omega
    have hLR := SLP_LR R J lu hS
    refine ⟨⟨evalWord R lu, lu, rfl⟩, ⟨evalWord R lv, lv, rfl⟩, (conv R J _).mpr hLR,
      ⟨lv, hlv, rfl⟩, funext fun v => (hcomp v).symm, ?_⟩
    have t1 := weylLength_eq R w
    have t2 := weylLength_eq R ⟨evalWord R lu, lu, rfl⟩
    have t3 := weylLength_eq R ⟨evalWord R lv, lv, rfl⟩
    have : w.1 = evalWord R (lu ++ lv) := funext fun v => by rw [evalWord_append, hcomp]
    rw [this] at t1
    have a := additive R J lu hLR lv hlv
    dsimp only at t2 t3
    omega
  · intro u1 u2 v1 v2 h1 hv1 h2 hv2 e1 e2
    obtain ⟨lu1, hu1⟩ := u1.2
    obtain ⟨lu2, hu2⟩ := u2.2
    obtain ⟨l1, hl1J, hl1⟩ := hv1
    obtain ⟨l2, hl2J, hl2⟩ := hv2
    have LR1 : LR R J (evalWord R lu1) := by rw [← hu1]; exact (conv R J u1).mp h1
    have LR2 : LR R J (evalWord R lu2) := by rw [← hu2]; exact (conv R J u2).mp h2
    have hJ12 : ∀ i ∈ l2 ++ l1.reverse, J i = true := by
      intro i hi; rcases List.mem_append.mp hi with h | h
      · exact hl2J i h
      · exact hl1J i (List.mem_reverse.mp h)
    have hJ21 : ∀ i ∈ l1 ++ l2.reverse, J i = true := by
      intro i hi; rcases List.mem_append.mp hi with h | h
      · exact hl1J i h
      · exact hl2J i (List.mem_reverse.mp h)
    have hw1 : ∀ x, w.1 x = evalWord R lu1 (evalWord R l1 x) := by
      intro x; rw [e1, hu1, hl1]; rfl
    have hw2 : ∀ x, w.1 x = evalWord R lu2 (evalWord R l2 x) := by
      intro x; rw [e2, hu2, hl2]; rfl
    have f1 : evalWord R lu1 = evalWord R (lu2 ++ (l2 ++ l1.reverse)) := by
      funext x
      rw [evalWord_append, evalWord_append, ← hw2, hw1, evalWord_rev']
    have f2 : evalWord R lu2 = evalWord R (lu1 ++ (l1 ++ l2.reverse)) := by
      funext x
      rw [evalWord_append, evalWord_append, ← hw1, hw2, evalWord_rev']
    have a1 := additive R J lu2 LR2 _ hJ12
    have a2 := additive R J lu1 LR1 _ hJ21
    rw [← f1] at a1
    rw [← f2] at a2
    have z : nlen R (evalWord R (l2 ++ l1.reverse)) = 0 := by omega
    have hid := nlen_zero R _ z
    have hu : u1 = u2 := by
      apply Subtype.ext
      rw [hu1, hu2, f1]
      funext x
      rw [evalWord_append, hid]
    refine ⟨hu, ?_⟩
    apply Subtype.ext
    rw [hl1, hl2]
    funext x
    have : evalWord R lu1 (evalWord R l1 x) = evalWord R lu1 (evalWord R l2 x) := by
      rw [← hw1, hw2, ← hu2, ← hu, hu1]
    have := congrArg (evalWord R lu1.reverse) this
    rwa [evalWord_rev, evalWord_rev] at this

def A2 : RootSystem 3 6 2 where
  root := ![![1,-1,0], ![0,1,-1], ![1,0,-1], ![-1,1,0], ![0,-1,1], ![-1,0,1]]
  root_inj := by
    intro α β h
    fin_cases α <;> fin_cases β <;> simp [funext_iff, Fin.forall_fin_succ] at h ⊢ <;> norm_num at h
  root_ne_zero := by
    intro α; fin_cases α <;> simp [dot, sumFin] <;> norm_num
  simple := ![0, 1]
  coord := ![![1,0], ![0,1], ![1,1], ![-1,0], ![0,-1], ![-1,-1]]
  root_eq_coord := by
    intro α k; fin_cases α <;> fin_cases k <;> simp [sumFin] <;> norm_num
  simple_lin_indep := by
    intro c h
    have h0 := h 0
    have h2 := h 2
    simp [sumFin] at h0 h2
    intro i; fin_cases i
    · simpa using h0
    · simpa using h2
  coord_sign := by
    intro α; fin_cases α <;> simp [Fin.forall_fin_succ]
  reduced_simple := by
    intro α i; fin_cases α <;> fin_cases i <;> simp [Fin.forall_fin_succ]
  neg_closed := by
    intro α; fin_cases α <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ] <;> norm_num
  refl_closed := by
    intro i α; fin_cases i <;> fin_cases α <;>
      simp [Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ, reflVec, dot, sumFin] <;> norm_num
  crystallographic := by
    intro i α
    refine ⟨![![2,-1,1,-2,1,-1], ![-1,2,1,1,-2,-1]] i α, ?_⟩
    fin_cases i <;> fin_cases α <;> simp [dot, sumFin] <;> norm_num

def B2 : RootSystem 2 8 2 where
  root := ![![1,-1], ![0,1], ![1,0], ![1,1], ![-1,1], ![0,-1], ![-1,0], ![-1,-1]]
  root_inj := by
    intro α β h
    fin_cases α <;> fin_cases β <;> simp [funext_iff, Fin.forall_fin_succ] at h ⊢ <;> norm_num at h
  root_ne_zero := by
    intro α; fin_cases α <;> simp [dot, sumFin]
  simple := ![0, 1]
  coord := ![![1,0], ![0,1], ![1,1], ![1,2], ![-1,0], ![0,-1], ![-1,-1], ![-1,-2]]
  root_eq_coord := by
    intro α k; fin_cases α <;> fin_cases k <;> simp [sumFin] <;> norm_num
  simple_lin_indep := by
    intro c h
    have h0 := h 0
    have h1 := h 1
    simp [sumFin] at h0 h1
    intro i; fin_cases i
    · simpa using h0
    · simp; linarith
  coord_sign := by
    intro α; fin_cases α <;> simp [Fin.forall_fin_succ]
  reduced_simple := by
    intro α i; fin_cases α <;> fin_cases i <;> simp [Fin.forall_fin_succ]
  neg_closed := by
    intro α; fin_cases α <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ]
  refl_closed := by
    intro i α; fin_cases i <;> fin_cases α <;>
      simp [Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ, reflVec, dot, sumFin] <;> norm_num
  crystallographic := by
    intro i α
    refine ⟨![![2,-1,1,0,-2,1,-1,0], ![-2,2,0,2,2,-2,0,-2]] i α, ?_⟩
    fin_cases i <;> fin_cases α <;> simp [dot, sumFin] <;> norm_num

lemma permAct3_formula (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ) (k : Fin 3) :
    permAct3 σ v k = if k = σ 0 then v 0 else if k = σ 1 then v 1 else v 2 := by
  have hk : k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
  unfold permAct3
  generalize σ.symm k = a at hk
  subst hk
  fin_cases a <;> simp

def wordOf (x y : Fin 3) : List (Fin 2) :=
  ![![[], [], [1]], ![[0], [], [0,1]], ![[1,0], [0,1,0], []]] x y

lemma perm_word (σ : Equiv.Perm (Fin 3)) : permAct3 σ = evalWord A2 (wordOf (σ 0) (σ 1)) := by
  have hxy : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  funext v k
  rw [permAct3_formula]
  generalize σ 0 = x at hxy ⊢
  generalize σ 1 = y at hxy ⊢
  fin_cases x <;> fin_cases y <;> fin_cases k <;>
    simp [wordOf, evalWord, reflVec, dot, sumFin, A2] at hxy ⊢ <;> ring

def JA : Fin 2 → Bool := ![true, false]

lemma lhs_iff (σ : Equiv.Perm (Fin 3)) :
    (∀ M : Fin 3 → Fin 3 → Rat, IsLeviBorel3 M → IsUpperTri3 (conjPerm3 σ M)) ↔
      (σ 0).val < (σ 1).val := by
  have hxy : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  constructor
  · intro h
    by_contra hlt
    have hlt' : (σ 1).val < (σ 0).val := by
      have : (σ 0).val ≠ (σ 1).val := fun e => hxy (Fin.ext e)
      omega
    have hM : IsLeviBorel3 (fun i j => if i = 0 ∧ j = 1 then 1 else 0) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · simp
      · simp
    have := h _ hM (σ 0) (σ 1) hlt'
    simp [conjPerm3] at this
  · intro hlt M ⟨hU, h02, h12⟩ i j hij
    show M (σ.symm i) (σ.symm j) = 0
    have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    generalize σ.symm i = a at hi ⊢
    generalize σ.symm j = b at hj ⊢
    subst hi hj
    fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta] at hij ⊢
    all_goals first
      | exact hU _ _ (by decide)
      | exact h02
      | exact h12
      | exact absurd hij (lt_irrefl _)
      | exact absurd hij (not_lt.mpr hlt.le)

lemma slp_iff (σ : Equiv.Perm (Fin 3)) :
    (∀ i : Fin 2, JA i = true → ∃ β : Fin 6, A2.root β = permAct3 σ (A2.root (A2.simple i)) ∧
      isPos A2 β = true) ↔ (σ 0).val < (σ 1).val := by
  have hxy : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; simp at this
  have e : ∀ β : Fin 6, A2.root β = permAct3 σ (A2.root (A2.simple 0)) ↔
      ∀ k, A2.root β k = if k = σ 0 then 1 else if k = σ 1 then -1 else 0 := by
    intro β
    rw [funext_iff]
    apply forall_congr'
    intro k
    rw [permAct3_formula]
    simp [A2]
  have e2 : (∀ i : Fin 2, JA i = true → ∃ β : Fin 6, A2.root β = permAct3 σ (A2.root (A2.simple i)) ∧
      isPos A2 β = true) ↔ ∃ β : Fin 6, A2.root β = permAct3 σ (A2.root (A2.simple 0)) ∧
      isPos A2 β = true := by
    constructor
    · intro h; exact h 0 rfl
    · intro h i hi; fin_cases i
      · exact h
      · simp [JA] at hi
  rw [e2]
  simp only [e]
  generalize σ 0 = x at hxy ⊢
  generalize σ 1 = y at hxy ⊢
  fin_cases x <;> fin_cases y <;>
    simp [Fin.exists_fin_succ, Fin.forall_fin_succ, A2, isPos, countFin] at hxy ⊢ <;> norm_num

end

theorem all_parts :
    (∀ (d m r : Nat) (R : RootSystem d m r) (J : Fin r → Bool),
      (∀ w : WeylElem R, IsLeviRep R J w ↔ SendsSimpleLeviPos R J w) ∧
      (∀ w : WeylElem R,
        (∃ u v : WeylElem R,
          IsLeviRep R J u ∧ InWeylLevi R J v ∧
          w.1 = weylComp u.1 v.1 ∧
          weylLength R w = weylLength R u + weylLength R v) ∧
        (∀ u1 u2 v1 v2 : WeylElem R,
          IsLeviRep R J u1 → InWeylLevi R J v1 →
          IsLeviRep R J u2 → InWeylLevi R J v2 →
          w.1 = weylComp u1.1 v1.1 → w.1 = weylComp u2.1 v2.1 →
          u1 = u2 ∧ v1 = v2))) ∧
    (∃ (R : RootSystem 3 6 2) (J : Fin 2 → Bool),
      (∀ σ : Equiv.Perm (Fin 3),
        ∃ h : InWeyl R (permAct3 σ),
          (∀ M : Fin 3 → Fin 3 → Rat, IsLeviBorel3 M → IsUpperTri3 (conjPerm3 σ M)) ↔
          IsLeviRep R J ⟨permAct3 σ, h⟩) ∧
      (∃ u1 u2 u3 : WeylElem R,
        IsLeviRep R J u1 ∧ IsLeviRep R J u2 ∧ IsLeviRep R J u3 ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3) ∧
      (∃ v : WeylElem R, InWeylLevi R J v ∧ v ≠ weylOne R)) ∧
    (∃ (R : RootSystem 2 8 2) (J : Fin 2 → Bool),
      (∃ u1 u2 u3 u4 : WeylElem R,
        IsLeviRep R J u1 ∧ IsLeviRep R J u2 ∧ IsLeviRep R J u3 ∧ IsLeviRep R J u4 ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4) ∧
      (∃ v : WeylElem R, InWeylLevi R J v ∧ v ≠ weylOne R)) := by
  refine ⟨fun d m r R J => part1 R J, ⟨A2, JA, ?_, ?_, ?_⟩, ⟨B2, JA, ?_, ?_⟩⟩
  · intro σ
    refine ⟨⟨_, perm_word σ⟩, ?_⟩
    rw [lhs_iff, ← slp_iff σ]
    exact ((part1 A2 JA).1 ⟨permAct3 σ, ⟨_, perm_word σ⟩⟩).symm
  · have pa := (part1 A2 JA).1
    refine ⟨⟨evalWord A2 [], [], rfl⟩, ⟨evalWord A2 [1], [1], rfl⟩, ⟨evalWord A2 [0,1], [0,1], rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨0, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, A2]
      · simp [JA] at hi
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨2, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, reflVec, dot, sumFin, A2] <;> norm_num
      · simp [JA] at hi
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨1, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, reflVec, dot, sumFin, A2] <;> norm_num
      · simp [JA] at hi
    all_goals
      intro h
      have h' := congrFun (congrArg Subtype.val h) ![0, 1, 2]
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp [evalWord, reflVec, dot, sumFin, A2] at h0 h1
      try norm_num at h0
      try norm_num at h1
  · refine ⟨⟨evalWord A2 [0], [0], rfl⟩, ⟨[0], by simp [JA], rfl⟩, ?_⟩
    intro h
    have h' := congrFun (congrArg Subtype.val h) ![0, 1, 2]
    have h0 := congrFun h' 0
    simp [weylOne, evalWord, reflVec, dot, sumFin, A2] at h0
  · have pa := (part1 B2 JA).1
    refine ⟨⟨evalWord B2 [], [], rfl⟩, ⟨evalWord B2 [1], [1], rfl⟩, ⟨evalWord B2 [0,1], [0,1], rfl⟩,
      ⟨evalWord B2 [1,0,1], [1,0,1], rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨0, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, B2]
      · simp [JA] at hi
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨3, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, reflVec, dot, sumFin, B2] <;> norm_num
      · simp [JA] at hi
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨3, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, reflVec, dot, sumFin, B2] <;> norm_num
      · simp [JA] at hi
    · refine (pa _).mpr ?_; intro i hi; fin_cases i
      · refine ⟨0, ?_, by decide⟩
        funext k; fin_cases k <;> simp [evalWord, reflVec, dot, sumFin, B2] <;> norm_num
      · simp [JA] at hi
    all_goals
      intro h
      have h' := congrFun (congrArg Subtype.val h) ![1, 2]
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp [evalWord, reflVec, dot, sumFin, B2] at h0 h1
      try norm_num at h0
      try norm_num at h1
  · refine ⟨⟨evalWord B2 [0], [0], rfl⟩, ⟨[0], by simp [JA], rfl⟩, ?_⟩
    intro h
    have h' := congrFun (congrArg Subtype.val h) ![1, 2]
    have h0 := congrFun h' 0
    simp [weylOne, evalWord, reflVec, dot, sumFin, B2] at h0
    norm_num at h0

end OMA.P263763

theorem OMA.solution : type_of% @OMA.S_mo_263763.main := OMA.P263763.all_parts
