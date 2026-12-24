import OMAStatements.S_mo_368306


namespace OMA.S_mo_368306.D195
inductive Desc {t : Nat} (T : RootedTree t) (d : Fin t) : Fin t → Prop where
  | self : Desc T d d
  | up {x : Fin t} : x.val ≠ 0 → Desc T d (T.parent x) → Desc T d x

theorem desc_step {t : Nat} (T : RootedTree t) (d x : Fin t) (hx : x ≠ d) (h0 : x.val ≠ 0) :
    Desc T d x ↔ Desc T d (T.parent x) := by
  constructor
  · intro h
    cases h with
    | self => exact absurd rfl hx
    | up _ h => exact h
  · intro h; exact Desc.up h0 h

theorem desc_root {t : Nat} (T : RootedTree t) : ∀ x : Fin t, Desc T ⟨0, T.pos⟩ x := by
  have key : ∀ n, ∀ x : Fin t, x.val ≤ n → Desc T ⟨0, T.pos⟩ x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have : x = ⟨0, T.pos⟩ := Fin.ext (by simp; omega)
      rw [this]; exact Desc.self
    | succ n ih =>
      intro x hx
      by_cases h0 : x.val = 0
      · have : x = ⟨0, T.pos⟩ := Fin.ext h0
        rw [this]; exact Desc.self
      · exact Desc.up h0 (ih _ (by have := T.parent_lt x h0; omega))
  intro x; exact key x.val x (Nat.le_refl _)

theorem desc_child {t : Nat} (T : RootedTree t) (u x : Fin t) (h : Desc T u x) (hx : x ≠ u) :
    ∃ c : Fin t, c.val ≠ 0 ∧ T.parent c = u ∧ Desc T c x := by
  induction h with
  | self => exact absurd rfl hx
  | @up y hy0 _ ih =>
    by_cases hp : T.parent y = u
    · exact ⟨y, hy0, hp, Desc.self⟩
    · obtain ⟨c, hc0, hcp, hcd⟩ := ih hp
      exact ⟨c, hc0, hcp, Desc.up hy0 hcd⟩

theorem child_gt {t : Nat} (T : RootedTree t) (u c : Fin t) (hc0 : c.val ≠ 0) (hcp : T.parent c = u) :
    u.val < c.val := by
  have := T.parent_lt c hc0; rw [hcp] at this; exact this

/-- invariance of Desc d along walks in A, assuming no edge of A leaves through d -/
theorem walk_inv {t : Nat} (T : RootedTree t) (A : Fin t → Bool) (d : Fin t)
    (hd : ∀ z : Fin t, A z = true → z.val ≠ 0 → A (T.parent z) = true → z ≠ d)
    {x y : Fin t} (hw : TreeWalk T A x y) : (Desc T d x ↔ Desc T d y) := by
  induction hw with
  | refl _ => exact Iff.rfl
  | @step a b c ha hab hbc ih =>
    have hb : A b = true := by cases hbc with
      | refl h => exact h
      | step h _ _ => exact h
    refine Iff.trans ?_ ih
    rcases hab with ⟨h0, hp⟩ | ⟨h0, hp⟩
    · subst hp; exact desc_step T d a (hd a ha h0 hb) h0
    · subst hp; exact (desc_step T d b (hd b hb h0 ha) h0).symm

theorem exMax {t : Nat} (P : Fin t → Prop) (h : ∃ x, P x) :
    ∃ u, P u ∧ ∀ v, P v → v.val ≤ u.val := by
  apply Classical.byContradiction
  intro hn
  have step : ∀ u, P u → ∃ v, P v ∧ u.val < v.val := by
    intro u hu
    apply Classical.byContradiction
    intro hv
    apply hn
    refine ⟨u, hu, fun v hv' => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hv ⟨v, hv', by omega⟩
  have key : ∀ k, ∃ x, P x ∧ k ≤ x.val := by
    intro k
    induction k with
    | zero => obtain ⟨x, hx⟩ := h; exact ⟨x, hx, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨x, hx, hk⟩ := ih
      obtain ⟨v, hv, hlt⟩ := step x hx
      exact ⟨v, hv, by omega⟩
  obtain ⟨x, _, hx⟩ := key t
  have := x.isLt; omega



theorem walk_sym {n m : Nat} (H : Hypergraph n m) (S : Fin n → Bool) {u v : Fin n}
    (h : WalkIn H S u v) : WalkIn H S v u := by
  have trans : ∀ {a b c : Fin n}, WalkIn H S a b → WalkIn H S b c → WalkIn H S a c := by
    intro a b c h1 h2
    induction h1 with
    | refl _ => exact h2
    | step ha hab _ ih => exact WalkIn.step ha hab (ih h2)
  induction h with
  | refl hv => exact WalkIn.refl hv
  | @step a b c ha hab hbc ih =>
    have hb : S b = true := by cases hbc with
      | refl h => exact h
      | step h _ _ => exact h
    obtain ⟨e, he1, he2⟩ := hab
    exact trans ih (WalkIn.step hb ⟨e, he2, he1⟩ (WalkIn.refl ha))

theorem walk_trans {n m : Nat} {H : Hypergraph n m} {S : Fin n → Bool} {a b c : Fin n}
    (h1 : WalkIn H S a b) (h2 : WalkIn H S b c) : WalkIn H S a c := by
  induction h1 with
  | refl _ => exact h2
  | step ha hab _ ih => exact WalkIn.step ha hab (ih h2)

theorem walk_start {n m : Nat} {H : Hypergraph n m} {S : Fin n → Bool} {a b : Fin n}
    (h : WalkIn H S a b) : S a = true := by
  cases h with
  | refl h => exact h
  | step h _ _ => exact h

/-- all bag nodes of a connected vertex set avoiding d's guard lie on the same side of Desc d -/
theorem set_inv {n m t : Nat} {H : Hypergraph n m} (D : GHD H t) (C : Fin n → Bool) (d : Fin t)
    (hd : ∀ v : Fin n, C v = true → ∀ z : Fin t, D.bag z v = true → z.val ≠ 0 →
      D.bag (D.T.parent z) v = true → z ≠ d)
    {v v' : Fin n} (hw : WalkIn H C v v') :
    ∀ x x' : Fin t, D.bag x v = true → D.bag x' v' = true → (Desc D.T d x ↔ Desc D.T d x') := by
  have one : ∀ v, C v = true → ∀ x x' : Fin t, D.bag x v = true → D.bag x' v = true →
      (Desc D.T d x ↔ Desc D.T d x') := by
    intro v hv x x' hx hx'
    exact walk_inv D.T (fun u => D.bag u v) d (hd v hv) ((D.running_intersection v).2 x x' hx hx')
  induction hw with
  | refl hv => intro x x' hx hx'; exact one _ hv x x' hx hx'
  | @step a b c ha hab hbc ih =>
    intro x x' hx hx'
    obtain ⟨e, hea, heb⟩ := hab
    obtain ⟨y, hy⟩ := D.edge_covered e
    exact Iff.trans (one a ha x y hx (hy a hea)) (ih y x' (hy b heb) hx')



theorem part1 : ∀ {n m r t k : Nat} {H : Hypergraph n m} (B : HBramble H r) (D : GHD H t),
      BrambleOrderGt B k → ¬ D.widthBound k := by
  intro n m r t k H B D hB hw
  let P : Fin t → Prop := fun u => ∀ i : Fin r, ∃ v x, B.elem i v = true ∧ D.bag x v = true ∧ Desc D.T u x
  have hP0 : P ⟨0, D.T.pos⟩ := by
    intro i
    obtain ⟨v, hv⟩ := (B.conn i).1
    obtain ⟨x, hx⟩ := (D.running_intersection v).1
    exact ⟨v, x, hv, hx, desc_root D.T x⟩
  obtain ⟨u, hu, hmax⟩ := exMax P ⟨_, hP0⟩
  have hall : ∀ i : Fin r, ∃ v, B.elem i v = true ∧ D.bag u v = true := by
    intro j
    apply Classical.byContradiction
    intro hn
    have hnu : ∀ v, B.elem j v = true → D.bag u v = false := by
      intro v hv
      cases hb : D.bag u v with
      | false => rfl
      | true => exact absurd ⟨v, hv, hb⟩ hn
    obtain ⟨v0, x0, hv0, hx0, hd0⟩ := hu j
    have hx0u : x0 ≠ u := by
      intro h; subst h; rw [hnu v0 hv0] at hx0; exact Bool.noConfusion hx0
    obtain ⟨c, hc0, hcp, hcd⟩ := desc_child D.T u x0 hd0 hx0u
    have hguard : ∀ v : Fin n, B.elem j v = true → ∀ z : Fin t, D.bag z v = true → z.val ≠ 0 →
        D.bag (D.T.parent z) v = true → z ≠ c := by
      intro v hv z _ _ hpz hzc
      subst hzc; rw [hcp, hnu v hv] at hpz; exact Bool.noConfusion hpz
    have hin : ∀ v x, B.elem j v = true → D.bag x v = true → Desc D.T c x := by
      intro v x hv hx
      exact (set_inv D (B.elem j) c hguard ((B.conn j).2 v0 v hv0 hv) x0 x hx0 hx).1 hcd
    have hPc : P c := by
      intro i
      rcases B.touch i j with ⟨v, hvi, hvj⟩ | ⟨a, b, hai, hbj, e, hea, heb⟩
      · obtain ⟨x, hx⟩ := (D.running_intersection v).1
        exact ⟨v, x, hvi, hx, hin v x hvj hx⟩
      · obtain ⟨y, hy⟩ := D.edge_covered e
        exact ⟨a, y, hai, hy a hea, hin b y hbj (hy b heb)⟩
    have := hmax c hPc
    have := child_gt D.T u c hc0 hcp
    omega
  obtain ⟨i, hi⟩ := hB (D.cover u) (hw u)
  apply hi
  obtain ⟨v, hv, hbu⟩ := hall i
  exact ⟨v, hv, D.bag_covered u v hbu⟩



theorem sum_mono : ∀ {n : Nat} (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g := by
  intro n
  induction n with
  | zero => intro f g _; exact Nat.le_refl _
  | succ n ih =>
    intro f g h
    show sumFin (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩ ≤ sumFin (fun i : Fin n => g ⟨i.val, _⟩) + g ⟨n, _⟩
    exact Nat.add_le_add (ih _ _ (fun i => h _)) (h _)

theorem sum_add : ∀ {n : Nat} (f g : Fin n → Nat), sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    show sumFin (fun i : Fin n => f ⟨i.val, _⟩ + g ⟨i.val, _⟩) + (f ⟨n, _⟩ + g ⟨n, _⟩) =
      (sumFin (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩) + (sumFin (fun i : Fin n => g ⟨i.val, _⟩) + g ⟨n, _⟩)
    rw [ih (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem ws_mono {n : Nat} (w : Fin n → Nat) (A B : Fin n → Bool) (h : ∀ v, A v = true → B v = true) :
    weightSum w A ≤ weightSum w B := by
  apply sum_mono
  intro v
  cases hA : A v with
  | false => exact Nat.zero_le _
  | true => rw [h v hA]; exact Nat.le_refl _

theorem ws_le {n : Nat} (w : Fin n → Nat) (A : Fin n → Bool) : weightSum w A ≤ sumFin w := by
  apply sum_mono
  intro v
  cases A v with
  | false => exact Nat.zero_le _
  | true => exact Nat.le_refl _

theorem ws_all {n : Nat} (w : Fin n → Nat) : weightSum w (fun _ => true) = sumFin w := rfl

theorem ws_disj {n : Nat} (w : Fin n → Nat) (A B : Fin n → Bool)
    (h : ∀ v, A v = true → B v = false) : weightSum w A + weightSum w B ≤ sumFin w := by
  unfold weightSum
  rw [← sum_add]
  apply sum_mono
  intro v
  cases hA : A v with
  | false => cases B v <;> simp
  | true => rw [h v hA]; simp

theorem part2 : ∀ {n m t k : Nat} {H : Hypergraph n m} (D : GHD H t),
      D.widthBound k →
      ∀ w : Fin n → Nat,
        ∃ L : List (Fin m), L.length ≤ k ∧
          ∀ C : Fin n → Bool, IsConnected H C →
            (∀ v : Fin n, C v = true → ¬ EdgeCoverSet H L v) →
            2 * weightSum w C ≤ sumFin w := by
  intro n m t k H D hwb w
  open Classical in
  let low : Fin t → Fin n → Bool := fun x v => decide (∀ z, D.bag z v = true → Desc D.T x z)
  have hlow : ∀ x v, low x v = true ↔ (∀ z, D.bag z v = true → Desc D.T x z) := by
    intro x v; exact decide_eq_true_iff
  by_cases hW : sumFin w = 0
  · refine ⟨[], Nat.zero_le _, fun C _ _ => ?_⟩
    have := ws_le w C; omega
  have hP0 : sumFin w < 2 * weightSum w (low ⟨0, D.T.pos⟩) := by
    have : weightSum w (low ⟨0, D.T.pos⟩) = sumFin w := by
      rw [← ws_all]
      apply Nat.le_antisymm (ws_mono _ _ _ (fun _ _ => rfl))
      apply ws_mono
      intro v _
      exact (hlow _ v).2 (fun z _ => desc_root D.T z)
    omega
  obtain ⟨u, hu, hmax⟩ := exMax (fun x => sumFin w < 2 * weightSum w (low x)) ⟨_, hP0⟩
  refine ⟨D.cover u, hwb u, fun C hC hav => ?_⟩
  have hnu : ∀ v, C v = true → D.bag u v = false := by
    intro v hv
    cases hb : D.bag u v with
    | false => rfl
    | true => exact absurd (D.bag_covered u v hb) (hav v hv)
  obtain ⟨v0, hv0⟩ := hC.1
  obtain ⟨x0, hx0⟩ : ∃ x, D.bag x v0 = true := (D.running_intersection v0).1
  by_cases hd0 : Desc D.T u x0
  · have hx0u : x0 ≠ u := by
      intro h; subst h; rw [hnu v0 hv0] at hx0; exact Bool.noConfusion hx0
    obtain ⟨c, hc0, hcp, hcd⟩ := desc_child D.T u x0 hd0 hx0u
    have hguard : ∀ v : Fin n, C v = true → ∀ z : Fin t, D.bag z v = true → z.val ≠ 0 →
        D.bag (D.T.parent z) v = true → z ≠ c := by
      intro v hv z _ _ hpz hzc
      subst hzc; rw [hcp, hnu v hv] at hpz; exact Bool.noConfusion hpz
    have hsub : ∀ v, C v = true → low c v = true := by
      intro v hv
      refine (hlow c v).2 (fun z hz => ?_)
      exact (set_inv D C c hguard (hC.2 v0 v hv0 hv) x0 z hx0 hz).1 hcd
    have h1 := ws_mono w C (low c) hsub
    have h2 : ¬ (sumFin w < 2 * weightSum w (low c)) := by
      intro hc
      have := hmax c hc
      have := child_gt D.T u c hc0 hcp
      omega
    omega
  · have hguard : ∀ v : Fin n, C v = true → ∀ z : Fin t, D.bag z v = true → z.val ≠ 0 →
        D.bag (D.T.parent z) v = true → z ≠ u := by
      intro v hv z hz _ _ hzu
      subst hzu; rw [hnu v hv] at hz; exact Bool.noConfusion hz
    have hdisj : ∀ v, C v = true → low u v = false := by
      intro v hv
      cases hl : low u v with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨z, hz⟩ : ∃ x, D.bag x v = true := (D.running_intersection v).1
        have hdz := (hlow u v).1 hl z hz
        exact hd0 ((set_inv D C u hguard (hC.2 v0 v hv0 hv) x0 z hx0 hz).2 hdz)
    have := ws_disj w C (low u) hdisj
    omega



theorem ph : ∀ (g : Nat) (l : List Nat), l.length < g → ∃ r, r < g ∧ r ∉ l := by
  intro g
  induction g with
  | zero => intro l h; exact absurd h (Nat.not_lt_zero _)
  | succ g ih =>
    intro l hl
    by_cases hg : g ∈ l
    · have hlen := List.length_erase_of_mem hg
      have hpos := List.length_pos_of_mem hg
      obtain ⟨r, hr, hrn⟩ := ih (l.erase g) (by omega)
      refine ⟨r, by omega, fun hm => hrn ?_⟩
      exact (List.mem_erase_of_ne (Nat.ne_of_lt hr)).2 hm
    · exact ⟨g, Nat.lt_succ_self _, hg⟩

def pairs {m : Nat} (f g : Fin m → Nat) : List (Fin m) → List Nat
  | [] => []
  | e :: L => f e :: g e :: pairs f g L

theorem pairs_len {m : Nat} (f g : Fin m → Nat) : ∀ L : List (Fin m), (pairs f g L).length = 2 * L.length
  | [] => rfl
  | e :: L => by
    show (pairs f g L).length + 1 + 1 = 2 * (L.length + 1)
    rw [pairs_len f g L]; omega

theorem pairs_mem {m : Nat} (f g : Fin m → Nat) : ∀ (L : List (Fin m)) (e : Fin m), e ∈ L →
    f e ∈ pairs f g L ∧ g e ∈ pairs f g L
  | [], e, h => absurd h List.not_mem_nil
  | a :: L, e, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have := pairs_mem f g L e h
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.2)⟩

theorem divmod_ab (n a b : Nat) (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb]; omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem lt_sq (n a b : Nat) (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this; omega

def knEdge (n : Nat) (a b : Fin n) : Fin (n * n) := ⟨a.val * n + b.val, lt_sq n a.val b.val a.isLt b.isLt⟩

theorem kn_adj (n : Nat) (a b : Fin n) : PrimalAdj (completeHypergraph n) a b := by
  refine ⟨knEdge n a b, ?_, ?_⟩
  · show decide (a.val = (a.val * n + b.val) / n ∨ a.val = (a.val * n + b.val) % n) = true
    rw [(divmod_ab n a.val b.val b.isLt).1]; simp
  · show decide (b.val = (a.val * n + b.val) / n ∨ b.val = (a.val * n + b.val) % n) = true
    rw [(divmod_ab n a.val b.val b.isLt).2]; simp

def knBramble (n : Nat) (hn : 0 < n) : HBramble (completeHypergraph n) n where
  pos := hn
  elem i v := decide (v = i)
  conn i := by
    refine ⟨⟨i, by simp⟩, fun u v hu hv => ?_⟩
    have hu' : u = i := of_decide_eq_true hu
    have hv' : v = i := of_decide_eq_true hv
    subst hu'; subst hv'
    exact WalkIn.refl hu
  touch i j := Or.inr ⟨i, j, by simp, by simp, kn_adj n i j⟩

theorem kn_order (n k : Nat) (hn : 0 < n) (hk : 2 * k < n) : BrambleOrderGt (knBramble n hn) k := by
  intro L hL
  let f : Fin (n * n) → Nat := fun e => e.val / n
  let g : Fin (n * n) → Nat := fun e => e.val % n
  obtain ⟨r, hr, hrn⟩ := ph n (pairs f g L) (by rw [pairs_len]; omega)
  refine ⟨⟨r, hr⟩, fun ⟨v, hv, e, he, hev⟩ => hrn ?_⟩
  have hv' : v = ⟨r, hr⟩ := of_decide_eq_true hv
  subst hv'
  have hev' : r = e.val / n ∨ r = e.val % n := of_decide_eq_true hev
  rcases hev' with h | h
  · rw [h]; exact (pairs_mem f g L e he).1
  · rw [h]; exact (pairs_mem f g L e he).2

def tree1 : RootedTree 1 where
  pos := Nat.one_pos
  parent := id
  root_parent := rfl
  parent_lt i h := absurd (by have := i.isLt; omega) h

def knCover (n : Nat) (hn : 1 ≤ n) : List (Fin (n * n)) :=
  List.ofFn (fun i : Fin ((n + 1) / 2) =>
    knEdge n ⟨2 * i.val, by have := i.isLt; omega⟩ ⟨min (2 * i.val + 1) (n - 1), by omega⟩)

def knGHD (n : Nat) (hn : 1 ≤ n) : GHD (completeHypergraph n) 1 where
  T := tree1
  bag _ _ := true
  cover _ := knCover n hn
  bag_covered u v _ := by
    have hv := v.isLt
    refine ⟨knEdge n ⟨2 * (v.val / 2), by omega⟩ ⟨min (2 * (v.val / 2) + 1) (n - 1), by omega⟩, ?_, ?_⟩
    · exact List.mem_ofFn.2 ⟨⟨v.val / 2, by omega⟩, rfl⟩
    · show decide (v.val = (2 * (v.val / 2) * n + min (2 * (v.val / 2) + 1) (n - 1)) / n ∨
        v.val = (2 * (v.val / 2) * n + min (2 * (v.val / 2) + 1) (n - 1)) % n) = true
      have h2 := divmod_ab n (2 * (v.val / 2)) (min (2 * (v.val / 2) + 1) (n - 1)) (by omega)
      rw [h2.1, h2.2]
      apply decide_eq_true
      omega
  edge_covered e := ⟨⟨0, Nat.one_pos⟩, fun _ _ => rfl⟩
  running_intersection v := by
    refine ⟨⟨⟨0, Nat.one_pos⟩, rfl⟩, fun x y _ _ => ?_⟩
    have : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
    subst this
    exact TreeWalk.refl rfl

theorem part3 : ∀ n : Nat, 1 ≤ n →
      (∀ k : Nat, 2 * k < n →
        (∃ B : HBramble (completeHypergraph n) n, BrambleOrderGt B k) ∧
        (∀ {t : Nat} (D : GHD (completeHypergraph n) t), ¬ D.widthBound k)) ∧
      (∃ D : GHD (completeHypergraph n) 1, D.widthBound ((n + 1) / 2)) := by
  intro n hn
  refine ⟨fun k hk => ⟨⟨knBramble n hn, kn_order n k hn hk⟩,
    fun D => part1 (knBramble n hn) D (kn_order n k hn hk)⟩, ⟨knGHD n hn, fun u => ?_⟩⟩
  show (knCover n hn).length ≤ (n + 1) / 2
  unfold knCover; rw [List.length_ofFn]; exact Nat.le_refl _



def vx (g r c : Nat) (hr : r < g) (hc : c < g) : Fin (g * g) := ⟨r * g + c, lt_sq g r c hr hc⟩

theorem vx_eta (g : Nat) (u : Fin (g * g)) (hg : 0 < g) :
    u = vx g (u.val / g) (u.val % g) (Nat.div_lt_of_lt_mul u.isLt) (Nat.mod_lt _ hg) := by
  apply Fin.ext
  show u.val = u.val / g * g + u.val % g
  have := Nat.div_add_mod u.val g
  rw [Nat.mul_comm] at this; omega

theorem vx_row (g r c : Nat) (hr : r < g) (hc : c < g) : (vx g r c hr hc).val / g = r :=
  (divmod_ab g r c hc).1

theorem vx_col (g r c : Nat) (hr : r < g) (hc : c < g) : (vx g r c hr hc).val % g = c :=
  (divmod_ab g r c hc).2

theorem grid_lt (g r c : Nat) (hr : r < g) (hc : c < g) : r * g + c < 2 * (g * g) := by
  have := lt_sq g r c hr hc; omega

theorem hadj (g r c : Nat) (hr : r < g) (hc : c + 1 < g) :
    PrimalAdj (gridHypergraph g) (vx g r c hr (by omega)) (vx g r (c + 1) hr hc) := by
  have hlt := lt_sq g r c hr (by omega)
  have dm := divmod_ab g r c (by omega)
  refine ⟨⟨r * g + c, grid_lt g r c hr (by omega)⟩, ?_, ?_⟩
  · show (if r * g + c < g * g then
        (if (r * g + c) % g + 1 < g then
          decide (r * g + c = (r * g + c) / g * g + (r * g + c) % g ∨
            r * g + c = (r * g + c) / g * g + ((r * g + c) % g + 1))
        else decide (r * g + c = (r * g + c) / g * g + (r * g + c) % g))
      else _) = true
    rw [if_pos hlt, dm.1, dm.2, if_pos hc]; simp
  · show (if r * g + c < g * g then
        (if (r * g + c) % g + 1 < g then
          decide (r * g + (c + 1) = (r * g + c) / g * g + (r * g + c) % g ∨
            r * g + (c + 1) = (r * g + c) / g * g + ((r * g + c) % g + 1))
        else decide (r * g + (c + 1) = (r * g + c) / g * g + (r * g + c) % g))
      else _) = true
    rw [if_pos hlt, dm.1, dm.2, if_pos hc]; simp

theorem vadj (g r c : Nat) (hr : r + 1 < g) (hc : c < g) :
    PrimalAdj (gridHypergraph g) (vx g r c (by omega) hc) (vx g (r + 1) c hr hc) := by
  have hlt := lt_sq g r c (by omega) hc
  have dm := divmod_ab g r c hc
  have hsub : g * g + (r * g + c) - g * g = r * g + c := by omega
  refine ⟨⟨g * g + (r * g + c), by omega⟩, ?_, ?_⟩
  · show (if g * g + (r * g + c) < g * g then _
      else
        (if (g * g + (r * g + c) - g * g) / g + 1 < g then
          decide (r * g + c = (g * g + (r * g + c) - g * g) / g * g + (g * g + (r * g + c) - g * g) % g ∨
            r * g + c = ((g * g + (r * g + c) - g * g) / g + 1) * g + (g * g + (r * g + c) - g * g) % g)
        else decide (r * g + c = (g * g + (r * g + c) - g * g) / g * g + (g * g + (r * g + c) - g * g) % g))) = true
    rw [if_neg (by omega), hsub, dm.1, dm.2, if_pos hr]; simp
  · show (if g * g + (r * g + c) < g * g then _
      else
        (if (g * g + (r * g + c) - g * g) / g + 1 < g then
          decide ((r + 1) * g + c = (g * g + (r * g + c) - g * g) / g * g + (g * g + (r * g + c) - g * g) % g ∨
            (r + 1) * g + c = ((g * g + (r * g + c) - g * g) / g + 1) * g + (g * g + (r * g + c) - g * g) % g)
        else decide ((r + 1) * g + c = (g * g + (r * g + c) - g * g) / g * g + (g * g + (r * g + c) - g * g) % g))) = true
    rw [if_neg (by omega), hsub, dm.1, dm.2, if_pos hr]; simp



theorem row_walk (g r : Nat) (hr : r < g) (S : Fin (g * g) → Bool)
    (hS : ∀ c (hc : c < g), S (vx g r c hr hc) = true) :
    ∀ d a (ha : a < g) (hb : a + d < g), WalkIn (gridHypergraph g) S (vx g r a hr ha) (vx g r (a + d) hr hb) := by
  intro d
  induction d with
  | zero => intro a ha hb; exact WalkIn.refl (hS a ha)
  | succ d ih =>
    intro a ha hb
    have e : vx g r (a + (d + 1)) hr hb = vx g r (a + 1 + d) hr (by omega) := Fin.ext (by
      show r * g + (a + (d + 1)) = r * g + (a + 1 + d); omega)
    rw [e]
    exact WalkIn.step (hS a ha) (hadj g r a hr (by omega)) (ih (a + 1) (by omega) (by omega))

theorem col_walk (g c : Nat) (hc : c < g) (S : Fin (g * g) → Bool)
    (hS : ∀ r (hr : r < g), S (vx g r c hr hc) = true) :
    ∀ d a (ha : a < g) (hb : a + d < g), WalkIn (gridHypergraph g) S (vx g a c ha hc) (vx g (a + d) c hb hc) := by
  intro d
  induction d with
  | zero => intro a ha hb; exact WalkIn.refl (hS a ha)
  | succ d ih =>
    intro a ha hb
    have e : vx g (a + (d + 1)) c hb hc = vx g (a + 1 + d) c (by omega) hc := Fin.ext (by
      show (a + (d + 1)) * g + c = (a + 1 + d) * g + c; rw [show a + (d + 1) = a + 1 + d by omega])
    rw [e]
    exact WalkIn.step (hS a ha) (vadj g a c (by omega) hc) (ih (a + 1) (by omega) (by omega))

theorem row_walk2 (g r : Nat) (hr : r < g) (S : Fin (g * g) → Bool)
    (hS : ∀ c (hc : c < g), S (vx g r c hr hc) = true) (a b : Nat) (ha : a < g) (hb : b < g) :
    WalkIn (gridHypergraph g) S (vx g r a hr ha) (vx g r b hr hb) := by
  rcases Nat.le_total a b with h | h
  · have e : vx g r b hr hb = vx g r (a + (b - a)) hr (by omega) := Fin.ext (by
      show r * g + b = r * g + (a + (b - a)); omega)
    rw [e]; exact row_walk g r hr S hS (b - a) a ha _
  · have e : vx g r a hr ha = vx g r (b + (a - b)) hr (by omega) := Fin.ext (by
      show r * g + a = r * g + (b + (a - b)); omega)
    rw [e]; exact walk_sym _ _ (row_walk g r hr S hS (a - b) b hb _)

theorem col_walk2 (g c : Nat) (hc : c < g) (S : Fin (g * g) → Bool)
    (hS : ∀ r (hr : r < g), S (vx g r c hr hc) = true) (a b : Nat) (ha : a < g) (hb : b < g) :
    WalkIn (gridHypergraph g) S (vx g a c ha hc) (vx g b c hb hc) := by
  rcases Nat.le_total a b with h | h
  · have e : vx g b c hb hc = vx g (a + (b - a)) c (by omega) hc := Fin.ext (by
      show b * g + c = (a + (b - a)) * g + c; rw [show a + (b - a) = b by omega])
    rw [e]; exact col_walk g c hc S hS (b - a) a ha _
  · have e : vx g a c ha hc = vx g (b + (a - b)) c (by omega) hc := Fin.ext (by
      show a * g + c = (b + (a - b)) * g + c; rw [show b + (a - b) = a by omega])
    rw [e]; exact walk_sym _ _ (col_walk g c hc S hS (a - b) b hb _)

def cross (g : Nat) (i : Fin (g * g)) : Fin (g * g) → Bool :=
  fun v => decide (v.val / g = i.val / g ∨ v.val % g = i.val % g)

/-- every vertex of a cross walks to the centre -/
theorem cross_to_center (g : Nat) (hg : 0 < g) (i u : Fin (g * g)) (hu : cross g i u = true) :
    WalkIn (gridHypergraph g) (cross g i) u
      (vx g (i.val / g) (i.val % g) (Nat.div_lt_of_lt_mul i.isLt) (Nat.mod_lt _ hg)) := by
  have hr0 : i.val / g < g := Nat.div_lt_of_lt_mul i.isLt
  have hc0 : i.val % g < g := Nat.mod_lt _ hg
  have hu' : u.val / g = i.val / g ∨ u.val % g = i.val % g := of_decide_eq_true hu
  rw [vx_eta g u hg]
  rcases hu' with h | h
  · have e : vx g (u.val / g) (u.val % g) (Nat.div_lt_of_lt_mul u.isLt) (Nat.mod_lt _ hg) =
        vx g (i.val / g) (u.val % g) hr0 (Nat.mod_lt _ hg) := Fin.ext (by
      show u.val / g * g + u.val % g = i.val / g * g + u.val % g; rw [h])
    rw [e]
    apply row_walk2 g _ hr0
    intro c hc; apply decide_eq_true; left; exact vx_row g _ c hr0 hc
  · have e : vx g (u.val / g) (u.val % g) (Nat.div_lt_of_lt_mul u.isLt) (Nat.mod_lt _ hg) =
        vx g (u.val / g) (i.val % g) (Nat.div_lt_of_lt_mul u.isLt) hc0 := Fin.ext (by
      show u.val / g * g + u.val % g = u.val / g * g + i.val % g; rw [h])
    rw [e]
    apply col_walk2 g _ hc0
    intro r hr; apply decide_eq_true; right; exact vx_col g r _ hr hc0

def gridBramble (g : Nat) (hg : 0 < g) : HBramble (gridHypergraph g) (g * g) where
  pos := Nat.mul_pos hg hg
  elem := cross g
  conn i := by
    refine ⟨⟨i, decide_eq_true (Or.inl rfl)⟩, fun u v hu hv => ?_⟩
    exact walk_trans (cross_to_center g hg i u hu) (walk_sym _ _ (cross_to_center g hg i v hv))
  touch i j := by
    have hr : i.val / g < g := Nat.div_lt_of_lt_mul i.isLt
    have hc : j.val % g < g := Nat.mod_lt _ hg
    refine Or.inl ⟨vx g (i.val / g) (j.val % g) hr hc, ?_, ?_⟩
    · apply decide_eq_true; left; exact vx_row g _ _ hr hc
    · apply decide_eq_true; right; exact vx_col g _ _ hr hc



def rowA (g : Nat) (e : Fin (2 * (g * g))) : Nat := if e.val < g * g then e.val / g else (e.val - g * g) / g
def rowB (g : Nat) (e : Fin (2 * (g * g))) : Nat := if e.val < g * g then e.val / g else (e.val - g * g) / g + 1
def colA (g : Nat) (e : Fin (2 * (g * g))) : Nat := if e.val < g * g then e.val % g else (e.val - g * g) % g
def colB (g : Nat) (e : Fin (2 * (g * g))) : Nat := if e.val < g * g then e.val % g + 1 else (e.val - g * g) % g

theorem inc_rc (g : Nat) (hg : 0 < g) (e : Fin (2 * (g * g))) (v : Fin (g * g))
    (h : (gridHypergraph g).inc e v = true) :
    (v.val / g = rowA g e ∨ v.val / g = rowB g e) ∧ (v.val % g = colA g e ∨ v.val % g = colB g e) := by
  unfold gridHypergraph at h
  simp only at h
  unfold rowA rowB colA colB
  by_cases he : e.val < g * g
  · rw [if_pos he] at h
    rw [if_pos he, if_pos he, if_pos he, if_pos he]
    have hc : e.val % g < g := Nat.mod_lt _ hg
    by_cases hc1 : e.val % g + 1 < g
    · rw [if_pos hc1] at h
      rcases of_decide_eq_true h with h | h
      · rw [h, (divmod_ab g _ _ hc).1, (divmod_ab g _ _ hc).2]; omega
      · rw [h, (divmod_ab g _ _ hc1).1, (divmod_ab g _ _ hc1).2]; omega
    · rw [if_neg hc1] at h
      have h := of_decide_eq_true h
      rw [h, (divmod_ab g _ _ hc).1, (divmod_ab g _ _ hc).2]; omega
  · rw [if_neg he] at h
    rw [if_neg he, if_neg he, if_neg he, if_neg he]
    have hc : (e.val - g * g) % g < g := Nat.mod_lt _ hg
    by_cases hr1 : (e.val - g * g) / g + 1 < g
    · rw [if_pos hr1] at h
      rcases of_decide_eq_true h with h | h
      · rw [h, (divmod_ab g _ _ hc).1, (divmod_ab g _ _ hc).2]; omega
      · rw [h, (divmod_ab g _ _ hc).1, (divmod_ab g _ _ hc).2]; omega
    · rw [if_neg hr1] at h
      have h := of_decide_eq_true h
      rw [h, (divmod_ab g _ _ hc).1, (divmod_ab g _ _ hc).2]; omega

theorem grid_order (g k : Nat) (hg : 0 < g) (hk : 2 * k < g) : BrambleOrderGt (gridBramble g hg) k := by
  intro L hL
  obtain ⟨r, hr, hrn⟩ := ph g (pairs (rowA g) (rowB g) L) (by rw [pairs_len]; omega)
  obtain ⟨c, hc, hcn⟩ := ph g (pairs (colA g) (colB g) L) (by rw [pairs_len]; omega)
  refine ⟨vx g r c hr hc, fun ⟨v, hv, e, he, hev⟩ => ?_⟩
  have hv' : v.val / g = (vx g r c hr hc).val / g ∨ v.val % g = (vx g r c hr hc).val % g :=
    of_decide_eq_true hv
  rw [vx_row, vx_col] at hv'
  have hrc := inc_rc g hg e v hev
  have mr := pairs_mem (rowA g) (rowB g) L e he
  have mc := pairs_mem (colA g) (colB g) L e he
  rcases hv' with h | h
  · apply hrn; rw [← h]
    rcases hrc.1 with h' | h' <;> rw [h']
    · exact mr.1
    · exact mr.2
  · apply hcn; rw [← h]
    rcases hrc.2 with h' | h' <;> rw [h']
    · exact mc.1
    · exact mc.2

theorem part4 : ∀ g : Nat, 1 ≤ g →
      ∀ k : Nat, 2 * k < g →
        (∃ B : HBramble (gridHypergraph g) (g * g), BrambleOrderGt B k) ∧
        (∀ {t : Nat} (D : GHD (gridHypergraph g) t), ¬ D.widthBound k) := by
  intro g hg k hk
  exact ⟨⟨gridBramble g hg, grid_order g k hg hk⟩, fun D => part1 (gridBramble g hg) D (grid_order g k hg hk)⟩

end OMA.S_mo_368306.D195

theorem OMA.solution : type_of% @OMA.S_mo_368306.main :=
  ⟨OMA.S_mo_368306.D195.part1, OMA.S_mo_368306.D195.part2, OMA.S_mo_368306.D195.part3,
    OMA.S_mo_368306.D195.part4⟩
