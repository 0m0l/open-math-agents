import OMAStatements.S_mo_130216

open OMA.S_mo_130216

namespace MO130216

inductive Point
  | mid
  | z : Point → Point
  | o : Point → Point

open Point

def left : Point → Point
  | mid => z mid
  | z t => z (z t)
  | o mid => mid
  | o (z t) => z (o t)
  | o (o t) => o t

def right : Point → Point
  | mid => o mid
  | z mid => mid
  | z (z t) => z t
  | z (o t) => o (z t)
  | o t => o (o t)

def A : Equiv.Perm Point where
  toFun := left
  invFun := right
  left_inv := by
    intro x
    cases x with
    | mid => rfl
    | z t => rfl
    | o t => cases t <;> rfl
  right_inv := by
    intro x
    cases x with
    | mid => rfl
    | z t => cases t <;> rfl
    | o t => rfl

def under (p : Equiv.Perm Point) : Equiv.Perm Point where
  toFun
    | mid => mid
    | z t => z t
    | o t => o (p t)
  invFun
    | mid => mid
    | z t => z t
    | o t => o (p.symm t)
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp

def P : ℕ → Equiv.Perm Point
  | 0 => A
  | n+1 => under (P n)

@[simp] lemma under_mid (p : Equiv.Perm Point) : under p mid = mid := rfl
@[simp] lemma under_z (p : Equiv.Perm Point) (t : Point) : under p (z t) = z t := rfl
@[simp] lemma under_o (p : Equiv.Perm Point) (t : Point) : under p (o t) = o (p t) := rfl

lemma under_mul (p q : Equiv.Perm Point) : under (p * q) = under p * under q := by
  ext x
  cases x <;> rfl

lemma shift_relation (p : Equiv.Perm Point) : under p * A = A * under (under p) := by
  ext x
  change under p (left x) = left (under (under p) x)
  cases x with
  | mid => rfl
  | z t => rfl
  | o t => cases t <;> rfl

lemma perm_relation {i j : ℕ} (h : i < j) : P j * P i = P i * P (j+1) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact shift_relation (P j)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [P, ← under_mul]
      rw [ih (by omega : i < j)]
      rfl

abbrev Rels := ({comm (a * b⁻¹) (a⁻¹ * b * a),
    comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)} : Set (FreeGroup (Fin 2)))

abbrev gen (i : Fin 2) : ThompsonF := PresentedGroup.of i

def Y : ℕ → ThompsonF
  | 0 => gen 0
  | 1 => gen 1
  | n+2 => (gen 0)⁻¹ * Y (n+1) * gen 0

lemma conj_zero (n : ℕ) :
    (Y 0)⁻¹ * Y (n+1) * Y 0 = Y (n+2) := rfl

lemma commute_comm {G : Type*} [Group G] (x y : G)
    (h : x * y * x⁻¹ * y⁻¹ = 1) : x * y = y * x := by
  calc
    x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = y * x := by rw [h, one_mul]

lemma comm_of_mul {G : Type*} [Group G] (x y : G)
    (h : x * y = y * x) : x * y * x⁻¹ * y⁻¹ = 1 := by
  rw [h]
  group

lemma conj_left {G : Type*} [Group G] (A B C D : G)
    (ha : A⁻¹ * C * A = D) (hb : B⁻¹ * C * B = D) :
    (A * B⁻¹) * C = C * (A * B⁻¹) := by
  calc
    (A * B⁻¹) * C = A * (B⁻¹ * C * B) * B⁻¹ := by group
    _ = A * (A⁻¹ * C * A) * B⁻¹ := by rw [hb, ha]
    _ = C * (A * B⁻¹) := by group

lemma mul_to_conj {G : Type*} [Group G] {x y z : G} (h : y * x = x * z) :
    x⁻¹ * y * x = z := by
  rw [mul_assoc, h]
  group

def generators (i : Fin 2) : Equiv.Perm Point := P i.val

def rep : ThompsonF →* Equiv.Perm Point := by
  apply PresentedGroup.toGroup (f := generators) (rels := Rels)
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [OMA.S_mo_130216.comm, a, b, map_mul, map_inv]
    change (P 0 * (P 1)⁻¹) * ((P 0)⁻¹ * P 1 * P 0) *
      (P 0 * (P 1)⁻¹)⁻¹ * ((P 0)⁻¹ * P 1 * P 0)⁻¹ = 1
    rw [mul_to_conj (perm_relation (by decide : 0 < 1))]
    exact comm_of_mul _ _ (conj_left _ _ _ _
      (mul_to_conj (perm_relation (by decide : 0 < 2)))
      (mul_to_conj (perm_relation (by decide : 1 < 2))))
  · simp only [OMA.S_mo_130216.comm, a, b, map_mul, map_inv, map_pow]
    change (P 0 * (P 1)⁻¹) * ((P 0)⁻¹ ^ 2 * P 1 * P 0 ^ 2) *
      (P 0 * (P 1)⁻¹)⁻¹ * ((P 0)⁻¹ ^ 2 * P 1 * P 0 ^ 2)⁻¹ = 1
    have e : (P 0)⁻¹ ^ 2 * P 1 * P 0 ^ 2 = P 3 := by
      calc
        _ = (P 0)⁻¹ * ((P 0)⁻¹ * P 1 * P 0) * P 0 := by
          simp only [pow_two]
          group
        _ = _ := by
          rw [mul_to_conj (perm_relation (by decide : 0 < 1)),
            mul_to_conj (perm_relation (by decide : 0 < 2))]
    rw [e]
    exact comm_of_mul _ _ (conj_left _ _ _ _
      (mul_to_conj (perm_relation (by decide : 0 < 3)))
      (mul_to_conj (perm_relation (by decide : 1 < 3))))

@[simp] lemma rep_gen (i : Fin 2) : rep (gen i) = P i.val := by
  exact PresentedGroup.toGroup.of _

@[simp] lemma rep_Y (n : ℕ) : rep (Y n) = P n := by
  induction n using Nat.twoStepInduction with
  | zero => exact rep_gen 0
  | one => exact rep_gen 1
  | more n _ ih =>
    simp only [Y, map_mul, map_inv, ih, rep_gen]
    exact mul_to_conj (perm_relation (by omega : 0 < n+1))

lemma rel_two :
    (Y 0 * (Y 1)⁻¹) * Y 2 = Y 2 * (Y 0 * (Y 1)⁻¹) := by
  apply commute_comm
  have h := PresentedGroup.one_of_mem (rels := Rels)
    (x := comm (a * b⁻¹) (a⁻¹ * b * a)) (by simp)
  simp only [OMA.S_mo_130216.comm, map_mul, map_inv, a, b] at h
  exact h

lemma rel_three :
    (Y 0 * (Y 1)⁻¹) * Y 3 = Y 3 * (Y 0 * (Y 1)⁻¹) := by
  apply commute_comm
  have h := PresentedGroup.one_of_mem (rels := Rels)
    (x := comm (a * b⁻¹) (a⁻¹ ^ 2 * b * a ^ 2)) (by simp)
  have e : (Y 0)⁻¹ ^ 2 * Y 1 * Y 0 ^ 2 = Y 3 := by
    change _ = (Y 0)⁻¹ * ((Y 0)⁻¹ * Y 1 * Y 0) * Y 0
    simp only [pow_two]
    group
  simp only [OMA.S_mo_130216.comm, map_mul, map_inv, map_pow, a, b] at h
  change (Y 0 * (Y 1)⁻¹) * ((Y 0)⁻¹ ^ 2 * Y 1 * Y 0 ^ 2) *
    (Y 0 * (Y 1)⁻¹)⁻¹ * ((Y 0)⁻¹ ^ 2 * Y 1 * Y 0 ^ 2)⁻¹ = 1 at h
  rwa [e] at h

lemma conj_one_aux (n : ℕ)
    (h : (Y 0 * (Y 1)⁻¹) * Y (n+1) = Y (n+1) * (Y 0 * (Y 1)⁻¹)) :
    (Y 1)⁻¹ * Y (n+1) * Y 1 = Y (n+2) := by
  rw [← conj_zero n]
  calc
    (Y 1)⁻¹ * Y (n+1) * Y 1 =
        (Y 0)⁻¹ * ((Y 0 * (Y 1)⁻¹) * Y (n+1)) * Y 1 := by group
    _ = _ := by rw [h]; group

lemma comm_of_conj {G : Type*} [Group G] {d x y : G}
    (hx : d * x = x * d) (hy : d * y = y * d) :
    d * (x⁻¹ * y * x) = (x⁻¹ * y * x) * d := by
  exact ((show Commute d x from hx).inv_right.mul_right hy).mul_right hx

lemma conj_shift (i j : ℕ)
    (h : (Y (i+1))⁻¹ * Y (j+1) * Y (i+1) = Y (j+2)) :
    (Y (i+2))⁻¹ * Y (j+2) * Y (i+2) = Y (j+3) := by
  calc
    _ = (Y 0)⁻¹ * ((Y (i+1))⁻¹ * Y (j+1) * Y (i+1)) * Y 0 := by
      rw [← conj_zero i, ← conj_zero j]
      group
    _ = _ := by rw [h]; exact conj_zero (j+1)

lemma rel_all (n : ℕ) :
    (Y 0 * (Y 1)⁻¹) * Y (n+2) = Y (n+2) * (Y 0 * (Y 1)⁻¹) := by
  induction n using Nat.twoStepInduction with
  | zero => exact rel_two
  | one => exact rel_three
  | more n hn hs =>
    have e : (Y 2)⁻¹ * Y (n+3) * Y 2 = Y (n+4) :=
      conj_shift 0 (n+1) (conj_one_aux (n+1) hn)
    rw [← e]
    exact comm_of_conj rel_two hs

lemma conj_all {i j : ℕ} (h : i < j) : (Y i)⁻¹ * Y j * Y i = Y (j+1) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact conj_zero j
  | succ i ih =>
    cases i with
    | zero =>
      obtain _ | _ | n := j
      · omega
      · omega
      · exact conj_one_aux (n+1) (rel_all n)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => omega
        | succ j => exact conj_shift i j (ih (by omega : i+1 < j+1))

lemma pos_rel {i j : ℕ} (h : i < j) : Y j * Y i = Y i * Y (j+1) := by
  rw [← conj_all h]
  group

def W : List ℕ → ThompsonF
  | [] => 1
  | i :: l => Y i * W l

@[simp] lemma W_nil : W [] = 1 := rfl
@[simp] lemma W_cons (i : ℕ) (l : List ℕ) : W (i::l) = Y i * W l := rfl

lemma W_append (l m : List ℕ) : W (l ++ m) = W l * W m := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, mul_assoc]

lemma neg_push (i : ℕ) (p : List ℕ) :
    ∃ u v, (Y i)⁻¹ * W p = W u * (W v)⁻¹ := by
  induction p generalizing i with
  | nil => exact ⟨[], [i], by simp⟩
  | cons j p ih =>
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨u,v,e⟩ := ih i
      refine ⟨(j+1)::u,v,?_⟩
      simp only [W_cons]
      rw [← mul_assoc, show (Y i)⁻¹ * Y j = Y (j+1) * (Y i)⁻¹ by
        rw [← conj_all h]; group, mul_assoc, e]
      exact (mul_assoc _ _ _).symm
    · exact ⟨p, [], by simp⟩
    · obtain ⟨u,v,e⟩ := ih (i+1)
      refine ⟨j::u,v,?_⟩
      simp only [W_cons]
      rw [← mul_assoc, show (Y i)⁻¹ * Y j = Y j * (Y (i+1))⁻¹ by
        rw [← conj_all h]; group, mul_assoc, e]
      exact (mul_assoc _ _ _).symm

lemma neg_push_list (q p : List ℕ) : ∃ u v, (W q)⁻¹ * W p = W u * (W v)⁻¹ := by
  induction q generalizing p with
  | nil => exact ⟨p, [], by simp⟩
  | cons i q ih =>
    obtain ⟨u,v,e⟩ := neg_push i p
    obtain ⟨s,t,f⟩ := ih u
    refine ⟨s,v ++ t,?_⟩
    rw [W_cons, W_append, mul_inv_rev, mul_inv_rev, mul_assoc, e,
      ← mul_assoc, f, mul_assoc]

lemma fraction (g : ThompsonF) : ∃ p q, g = W p * (W q)⁻¹ := by
  induction g using PresentedGroup.induction_on with
  | H g =>
    induction g using FreeGroup.induction_on with
    | C1 => exact ⟨[], [], by simp⟩
    | of i =>
      fin_cases i
      · exact ⟨[0], [], by change Y 0 = _; simp⟩
      · exact ⟨[1], [], by change Y 1 = _; simp⟩
    | inv_of i _ =>
      fin_cases i
      · exact ⟨[], [0], by rw [map_inv]; change (Y 0)⁻¹ = _; simp⟩
      · exact ⟨[], [1], by rw [map_inv]; change (Y 1)⁻¹ = _; simp⟩
    | mul x y hx hy =>
      obtain ⟨p,q,e⟩ := hx
      obtain ⟨r,s,f⟩ := hy
      obtain ⟨u,v,h⟩ := neg_push_list q r
      refine ⟨p ++ u,s ++ v,?_⟩
      rw [map_mul, e, f, W_append, W_append, mul_inv_rev]
      calc
        _ = W p * ((W q)⁻¹ * W r) * (W s)⁻¹ := by group
        _ = _ := by rw [h]; group

def insertIdx (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: l => if i ≤ j then i :: j :: l else j :: insertIdx (i+1) l

lemma insert_value (i : ℕ) (l : List ℕ) :
    W (insertIdx i l) = Y i * W l := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    unfold insertIdx
    split
    · rfl
    · simp only [W_cons, ih]
      rw [← mul_assoc, ← mul_assoc, pos_rel (by omega : j < i)]

lemma insert_lower (k i : ℕ) (l : List ℕ) (hi : k ≤ i)
    (hl : ∀ j ∈ l, k ≤ j) : ∀ j ∈ insertIdx i l, k ≤ j := by
  induction l generalizing i with
  | nil => simpa [insertIdx]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ j ∈ l, k ≤ j := fun j hj => hl j (by simp [hj])
    unfold insertIdx
    split
    · simpa only [List.forall_mem_cons] using And.intro hi hl
    · rw [List.forall_mem_cons]
      exact ⟨ha, ih _ (by omega) ht⟩

lemma insert_sorted (i : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (insertIdx i l).Pairwise (· ≤ ·) := by
  induction l generalizing i with
  | nil => simp [insertIdx]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.pairwise_cons.mp h
    unfold insertIdx
    split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · assumption
      · exact le_trans (by assumption) (hj _ hk)
    · exact List.pairwise_cons.mpr ⟨insert_lower j _ _ (by omega) hj, ih _ hl⟩

lemma sort_word (l : List ℕ) : ∃ s : List ℕ, s.Pairwise (· ≤ ·) ∧ W l = W s := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i l ih =>
    obtain ⟨s,hs,e⟩ := ih
    exact ⟨insertIdx i s, insert_sorted i s hs, by rw [insert_value, W_cons, e]⟩

def shift (i : ℕ) (t : Point) : Point :=
  match i with
  | 0 => t
  | i+1 => o (shift i t)

lemma shift_inj (i : ℕ) : Function.Injective (shift i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => intro x y h; exact ih (Point.o.inj h)

lemma perm_shift (i j : ℕ) (t : Point) :
    P (i+j) (shift i t) = shift i (P j t) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add]
    change o (P (i+j) (shift i t)) = o (shift i (P j t))
    rw [ih]

def evalWord (l : List ℕ) (t : Point) : Point := rep (W l) t

@[simp] lemma eval_nil (t : Point) : evalWord [] t = t := by simp [evalWord]
@[simp] lemma eval_cons (i : ℕ) (l : List ℕ) (t : Point) :
    evalWord (i::l) t = P i (evalWord l t) := by
  simp [evalWord, Equiv.Perm.mul_apply]

lemma eval_fixed (i : ℕ) (l : List ℕ) (h : ∀ j ∈ l, i < j) :
    evalWord l (shift i mid) = shift i mid := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := h j (by simp)
    rw [eval_cons, ih (fun k hk => h k (by simp [hk]))]
    obtain ⟨d,hd⟩ : ∃ d, j = i + (d+1) := ⟨j-i-1, by omega⟩
    rw [hd, perm_shift]
    rfl

lemma perm_band (i j : ℕ) (h : i ≤ j) (t : Point) :
    ∃ u, P j (shift i (z t)) = shift i (z u) := by
  obtain ⟨d,hd⟩ : ∃ d, j = i+d := ⟨j-i, by omega⟩
  rw [hd, perm_shift]
  cases d with
  | zero => exact ⟨z t, rfl⟩
  | succ d => exact ⟨t, rfl⟩

lemma eval_band (i : ℕ) (l : List ℕ) (h : ∀ j ∈ l, i ≤ j) :
    evalWord l (shift i mid) = shift i mid ∨
      ∃ u, evalWord l (shift i mid) = shift i (z u) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := h j (by simp)
    rw [eval_cons]
    rcases ih (fun k hk => h k (by simp [hk])) with e | ⟨u,e⟩
    · rw [e]
      obtain ⟨d,hd⟩ : ∃ d, j = i+d := ⟨j-i, by omega⟩
      rw [hd, perm_shift]
      cases d with
      | zero => exact Or.inr ⟨mid,rfl⟩
      | succ d => exact Or.inl rfl
    · rw [e]
      exact Or.inr (perm_band i j hj u)

lemma eval_head (i : ℕ) (l : List ℕ) (h : ∀ j ∈ l, i ≤ j) :
    evalWord (i::l) (shift i mid) ≠ shift i mid := by
  rw [eval_cons]
  rcases eval_band i l h with e | ⟨u,e⟩
  · rw [e]
    have hp := perm_shift i 0 mid
    rw [Nat.add_zero] at hp
    rw [hp]
    intro bad
    exact Point.noConfusion (shift_inj i bad)
  · rw [e]
    obtain ⟨v,hv⟩ := perm_band i i le_rfl u
    rw [hv]
    intro bad
    exact Point.noConfusion (shift_inj i bad)

lemma sorted_unique (l m : List ℕ) (hl : l.Pairwise (· ≤ ·))
    (hm : m.Pairwise (· ≤ ·)) (h : ∀ t, evalWord l t = evalWord m t) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons j m =>
      exact False.elim (eval_head j m (List.pairwise_cons.mp hm).1 (by simpa using (h (shift j mid)).symm))
  | cons i l ih =>
    obtain ⟨hil,hl⟩ := List.pairwise_cons.mp hl
    cases m with
    | nil =>
      exact False.elim (eval_head i l hil (by simpa using h (shift i mid)))
    | cons j m =>
      obtain ⟨hjm,hmt⟩ := List.pairwise_cons.mp hm
      rcases lt_trichotomy i j with hij | rfl | hij
      · have e := eval_fixed i (j::m) (by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact lt_of_lt_of_le hij (hjm k hk))
        exact False.elim (eval_head i l hil ((h _).trans e))
      · congr 1
        apply ih m hl hmt
        intro t
        exact (P i).injective (by simpa only [eval_cons] using h t)
      · have e := eval_fixed j (i::l) (by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact lt_of_lt_of_le hij (hil k hk))
        exact False.elim (eval_head j m hjm ((h _).symm.trans e))

lemma rep_injective : Function.Injective rep := by
  apply (injective_iff_map_eq_one rep).2
  intro g hg
  obtain ⟨p,q,hg'⟩ := fraction g
  obtain ⟨l,hl,hp⟩ := sort_word p
  obtain ⟨m,hm,hq⟩ := sort_word q
  rw [hg', hp, hq] at hg ⊢
  simp only [map_mul, map_inv, mul_inv_eq_one] at hg
  have e := sorted_unique l m hl hm (fun t => DFunLike.congr_fun hg t)
  simp [e]

instance action : MulAction ThompsonF Point := MulAction.compHom Point rep

lemma smul_def (g : ThompsonF) (t : Point) : g • t = rep g t := rfl

lemma faithful : FaithfulSMul ThompsonF Point := by
  constructor
  intro g h e
  apply rep_injective
  ext t
  exact e t

def Reach (t : Point) : Prop := ∃ g : ThompsonF, g • mid = t

lemma reach_step {t : Point} (h : Reach t) (g : ThompsonF) : Reach (g • t) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨g*k, mul_smul g k mid⟩

lemma reach_left {t : Point} (h : Reach t) : Reach (left t) := by
  have s := reach_step h (gen 0)
  change Reach (rep (gen 0) t) at s
  rw [rep_gen] at s
  exact s

lemma reach_right {t : Point} (h : Reach t) : Reach (right t) := by
  have s := reach_step h (((gen 0)⁻¹))
  change Reach (rep (((gen 0)⁻¹)) t) at s
  rw [map_inv, rep_gen] at s
  exact s

lemma reach_under_left {t : Point} (h : Reach (o t)) : Reach (o (left t)) := by
  have s := reach_step h (gen 1)
  change Reach (rep (gen 1) (o t)) at s
  rw [rep_gen] at s
  exact s

lemma reach_under_right {t : Point} (h : Reach (o t)) : Reach (o (right t)) := by
  have s := reach_step h (((gen 1)⁻¹))
  change Reach (rep (((gen 1)⁻¹)) (o t)) at s
  rw [map_inv, rep_gen] at s
  exact s

lemma reach_oz (t : Point) (h : Reach (o t)) : Reach (o (z t)) := by
  induction t with
  | mid => exact reach_under_left h
  | z t => exact reach_under_left h
  | o t ih => exact reach_under_left (reach_right (ih (reach_left h)))

lemma reach_all (t : Point) : Reach t ∧ Reach (o t) := by
  induction t with
  | mid =>
    have h : Reach mid := ⟨1, one_smul _ _⟩
    exact ⟨h,reach_right h⟩
  | z t ih =>
    refine ⟨?_,reach_oz t ih.2⟩
    cases t with
    | mid => exact reach_left ih.1
    | z t => exact reach_left ih.1
    | o t => exact reach_left (reach_oz t ih.1)
  | o t ih => exact ⟨ih.2, reach_right ih.2⟩

lemma transitiveAction : MulAction.IsPretransitive ThompsonF Point := by
  constructor
  intro x y
  obtain ⟨g,rfl⟩ := (reach_all x).1
  obtain ⟨h,rfl⟩ := (reach_all y).1
  exact ⟨h*g⁻¹, by simp [mul_smul]⟩

def rank : Point → ℕ
  | mid => 1
  | z _ => 0
  | o t => rank t + 1

abbrev Adj := (schreier Point).Adj

lemma adjacent {x y : Point} (h : Adj x y) :
    y = left x ∨ y = right x ∨ y = P 1 x ∨ y = (P 1)⁻¹ x := by
  unfold Adj schreier at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨_,h | h⟩ := h
  · obtain ⟨i,e⟩ := h
    change y = rep (gen i) x at e
    rw [rep_gen] at e
    fin_cases i
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
  · obtain ⟨i,e⟩ := h
    change x = rep (gen i) y at e
    rw [rep_gen] at e
    have e' : y = (P i.val).symm x := by rw [e, Equiv.symm_apply_apply]
    fin_cases i
    · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr (Or.inr e'))

lemma not_three {a b c p q : Point} (ha : a = p ∨ a = q)
    (hb : b = p ∨ b = q) (hc : c = p ∨ c = q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  grind

lemma rank_zero_edges {x y : Point} (hx : rank x = 0) (h : Adj x y) :
    y = left x ∨ y = right x := by
  cases x with
  | mid => simp [rank] at hx
  | o t => simp [rank] at hx
  | z t =>
    have hn : z t ≠ y := h.ne
    rcases adjacent h with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (hn (by exact e.symm))
    · exact False.elim (hn (by exact e.symm))

lemma inverse_rank {x : Point} (h : 0 < rank x) : rank (right x) = rank x + 1 := by
  cases x with
  | mid => rfl
  | z t => simp [rank] at h
  | o t => rfl

lemma high_inverse {x : Point} (h : 2 ≤ rank x) : (P 1)⁻¹ x = right x := by
  cases x with
  | mid => simp [rank] at h
  | z t => simp [rank] at h
  | o t =>
    cases t with
    | mid => rfl
    | z t => simp [rank] at h
    | o t => rfl

lemma high_forward {x : Point} (h : 3 ≤ rank x) : P 1 x = left x := by
  cases x with
  | mid => simp [rank] at h
  | z t => simp [rank] at h
  | o t =>
    cases t with
    | mid => simp [rank] at h
    | z t => simp [rank] at h
    | o t =>
      cases t with
      | mid => rfl
      | z t => simp [rank] at h
      | o t => rfl

lemma rank_high_edges {x y : Point} (hx : 3 ≤ rank x) (h : Adj x y) :
    y = left x ∨ y = right x := by
  rcases adjacent h with e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inl (e.trans (high_forward hx))
  · exact Or.inr (e.trans (high_inverse (by omega)))

lemma rank_two_edges {x y : Point} (hx : rank x = 2) (hy : rank y ≤ 2)
    (h : Adj x y) : y = left x ∨ y = P 1 x := by
  have hr := inverse_rank (x := x) (by omega)
  rcases adjacent h with e | e | e | e
  · exact Or.inl e
  · rw [e] at hy
    omega
  · exact Or.inr e
  · rw [high_inverse (by omega : 2 ≤ rank x)] at e
    rw [e] at hy
    omega

lemma left_rank_one {x : Point} (h : rank x = 1) : rank (left x) = 0 := by
  cases x with
  | mid => rfl
  | z t => simp [rank] at h
  | o t =>
    cases t with
    | mid => simp [rank] at h
    | z t => rfl
    | o t => simp [rank] at h

lemma rank_one_edges {x y : Point} (hx : rank x = 1) (hy : rank y = 1)
    (h : Adj x y) : y = P 1 x ∨ y = (P 1)⁻¹ x := by
  have hl := left_rank_one hx
  have hr := inverse_rank (x := x) (by omega)
  rcases adjacent h with e | e | e | e
  · rw [e] at hy
    omega
  · rw [e] at hy
    omega
  · exact Or.inl e
  · exact Or.inr e

lemma child_edge (w : List Bool) (b : Bool) : binTree.Adj w (w ++ [b]) := by
  rw [binTree, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨b,rfl⟩⟩
  intro e
  have hh := congrArg List.length e
  simp at hh

lemma tree_three (f : binTree →g schreier Point) (hf : Function.Injective f)
    (w : List Bool) (b : Bool) :
    Adj (f (w ++ [b])) (f w) ∧
    Adj (f (w ++ [b])) (f ((w ++ [b]) ++ [false])) ∧
    Adj (f (w ++ [b])) (f ((w ++ [b]) ++ [true])) ∧
    f w ≠ f ((w ++ [b]) ++ [false]) ∧
    f w ≠ f ((w ++ [b]) ++ [true]) ∧
    f ((w ++ [b]) ++ [false]) ≠ f ((w ++ [b]) ++ [true]) := by
  refine ⟨(f.map_rel (child_edge w b)).symm,
    f.map_rel (child_edge _ false), f.map_rel (child_edge _ true), ?_, ?_, ?_⟩
  · intro e
    have hh := congrArg List.length (hf e)
    simp at hh
  · intro e
    have hh := congrArg List.length (hf e)
    simp at hh
  · intro e
    have hh := hf e
    simp at hh

lemma tree_middle (f : binTree →g schreier Point) (hf : Function.Injective f)
    (w : List Bool) (b : Bool) : 1 ≤ rank (f (w ++ [b])) ∧ rank (f (w ++ [b])) ≤ 2 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := tree_three f hf w b
  constructor
  · by_contra! h
    have hz : rank (f (w ++ [b])) = 0 := by omega
    exact not_three (rank_zero_edges hz ha) (rank_zero_edges hz hb) (rank_zero_edges hz hc)
      hab hac hbc
  · by_contra! h
    have hz : 3 ≤ rank (f (w ++ [b])) := by omega
    exact not_three (rank_high_edges hz ha) (rank_high_edges hz hb) (rank_high_edges hz hc)
      hab hac hbc

lemma tree_one (f : binTree →g schreier Point) (hf : Function.Injective f)
    (w : List Bool) (b c : Bool) : rank (f ((w ++ [b]) ++ [c])) = 1 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := tree_three f hf (w ++ [b]) c
  have h := tree_middle f hf (w ++ [b]) c
  by_contra hn
  have htwo : rank (f ((w ++ [b]) ++ [c])) = 2 := by omega
  exact not_three (rank_two_edges htwo (tree_middle f hf w b).2 ha)
    (rank_two_edges htwo (tree_middle f hf ((w ++ [b]) ++ [c]) false).2 hb)
    (rank_two_edges htwo (tree_middle f hf ((w ++ [b]) ++ [c]) true).2 hc) hab hac hbc

lemma no_tree : ¬ ∃ f : binTree →g schreier Point, Function.Injective f := by
  rintro ⟨f,hf⟩
  let w : List Bool := ([] ++ [false]) ++ [false]
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := tree_three f hf w false
  have h := tree_one f hf ([] ++ [false]) false false
  exact not_three (rank_one_edges h (tree_one f hf [] false false) ha)
    (rank_one_edges h (tree_one f hf w false false) hb)
    (rank_one_edges h (tree_one f hf w false true) hc) hab hac hbc

end MO130216

theorem OMA.solution : type_of% @OMA.S_mo_130216.main := by
  exact ⟨MO130216.Point, MO130216.action, MO130216.faithful,
    MO130216.transitiveAction, MO130216.no_tree⟩
