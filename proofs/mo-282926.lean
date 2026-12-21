import OMAStatements.S_mo_282926

open OMA.S_mo_282926

namespace OMA.P_mo_282926

section Grp
variable {G : Type} (M : GroupData G)

theorem inv_unique {a b : G} (h : M.mul a b = M.one) : b = M.inv a := by
  calc b = M.mul M.one b := (M.one_mul b).symm
    _ = M.mul (M.mul (M.inv a) a) b := by rw [M.inv_mul_cancel]
    _ = M.mul (M.inv a) (M.mul a b) := M.mul_assoc _ _ _
    _ = M.inv a := by rw [h, M.mul_one]

theorem inv_mul_rev (a b : G) : M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  symm; apply inv_unique M
  rw [M.mul_assoc, ← M.mul_assoc b, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

theorem inv_inv' (a : G) : M.inv (M.inv a) = a := (inv_unique M (M.inv_mul_cancel a)).symm

theorem inv_mul_self_mul (a b : G) : M.mul (M.inv a) (M.mul a b) = b := by
  rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]

theorem mul_inv_mul_self (a b : G) : M.mul a (M.mul (M.inv a) b) = b := by
  rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul]

theorem mul_inv_mul (a b : G) : M.mul (M.mul a (M.inv b)) b = a := by
  rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one]

theorem translate (g u v : G) : M.mul (M.inv (M.mul g u)) (M.mul g v) = M.mul (M.inv u) v := by
  rw [inv_mul_rev, M.mul_assoc, inv_mul_self_mul]

theorem inv_one' : M.inv M.one = M.one := (inv_unique M (M.mul_one M.one)).symm

theorem split3 (u v w : G) :
    M.mul (M.inv u) w = M.mul (M.mul (M.inv u) v) (M.mul (M.inv v) w) := by
  rw [M.mul_assoc, mul_inv_mul_self]

theorem eq_of_mul_inv {a b : G} (h : M.mul a (M.inv b) = M.one) : a = b := by
  rw [← mul_inv_mul M a b, h, M.one_mul]

theorem inCoset_one (H : G → Prop) (v : G) : InCosetSet G M H [M.one] v ↔ H v := by
  simp [InCosetSet, inv_one' M, M.mul_one]

end Grp

inductive Reach {G : Type} (M : GroupData G) (S : G → Prop) : G → G → Nat → Prop
  | refl (x : G) : Reach M S x x 0
  | step {x y z : G} {n : Nat} : S (M.mul (M.inv x) y) → Reach M S y z n → Reach M S x z (n + 1)

section Paths
variable {G : Type} (M : GroupData G)

theorem reach_of_isPath (S : G → Prop) : ∀ (p : List G) (x y : G), IsPath G M S p →
    p.head? = some x → p.getLast? = some y → Reach M S x y (p.length - 1)
  | [], _, _, h, _, _ => by simp [IsPath] at h
  | [u], x, y, _, hx, hy => by
      simp at hx hy; subst hx; subst hy; exact Reach.refl _
  | u :: v :: rest, x, y, h, hx, hy => by
      simp at hx; subst hx
      simp only [IsPath] at h
      rw [List.getLast?_cons_cons] at hy
      have h' := reach_of_isPath S (v :: rest) v y h.2 rfl hy
      have := Reach.step h.1 h'
      simpa using this

theorem path_of_reach (S : G → Prop) {x y : G} {n : Nat} (h : Reach M S x y n) :
    ∃ p, PathBetween G M S x y p ∧ p.length = n + 1 := by
  induction h with
  | refl x => exact ⟨[x], ⟨by simp [IsPath], rfl, rfl⟩, rfl⟩
  | @step x y z n hs _ ih =>
    obtain ⟨p, ⟨hp, hh, hl⟩, hlen⟩ := ih
    rcases p with _ | ⟨v, rest⟩
    · simp at hh
    · simp at hh; subst hh
      refine ⟨x :: v :: rest, ⟨?_, rfl, ?_⟩, ?_⟩
      · show S _ ∧ IsPath G M S (v :: rest)
        exact ⟨hs, hp⟩
      · rw [List.getLast?_cons_cons]; exact hl
      · simp at hlen ⊢; omega

theorem distLe_iff (S : G → Prop) (x y : G) (n : Nat) :
    DistLe G M S x y n ↔ ∃ m, m ≤ n ∧ Reach M S x y m := by
  constructor
  · rintro ⟨p, ⟨hp, hx, hy⟩, hle⟩
    exact ⟨_, hle, reach_of_isPath M S p x y hp hx hy⟩
  · rintro ⟨m, hm, hr⟩
    obtain ⟨p, hp, hlen⟩ := path_of_reach M S hr
    exact ⟨p, hp, by omega⟩

theorem reach_trans {S : G → Prop} {x y z : G} {n m : Nat} (h1 : Reach M S x y n)
    (h2 : Reach M S y z m) : Reach M S x z (n + m) := by
  revert h2
  induction h1 with
  | refl => intro h2; simpa using h2
  | step hs _ ih =>
    intro h2
    rw [Nat.add_right_comm]
    exact Reach.step hs (ih h2)

theorem reach_single {S : G → Prop} {x y : G} (hs : S (M.mul (M.inv x) y)) : Reach M S x y 1 :=
  Reach.step hs (Reach.refl y)

theorem reach_map {S : G → Prop} (g : G) {x y : G} {n : Nat} (h : Reach M S x y n) :
    Reach M S (M.mul g x) (M.mul g y) n := by
  induction h with
  | refl x => exact Reach.refl _
  | step hs _ ih =>
    refine Reach.step ?_ ih
    rw [translate]; exact hs

theorem reach_symm {S : G → Prop} (hS : ∀ s, S s → S (M.inv s)) {x y : G} {n : Nat}
    (h : Reach M S x y n) : Reach M S y x n := by
  induction h with
  | refl x => exact Reach.refl _
  | @step x y z n hs _ ih =>
    have e : M.mul (M.inv y) x = M.inv (M.mul (M.inv x) y) := by
      rw [inv_mul_rev, inv_inv']
    have h1 : Reach M S y x 1 := reach_single M (by rw [e]; exact hS _ hs)
    exact reach_trans M ih h1

theorem isPath_map (S : G → Prop) (g : G) : ∀ (p : List G), IsPath G M S p →
    IsPath G M S (p.map (M.mul g))
  | [], h => by simp [IsPath] at h
  | [_], _ => by simp [IsPath]
  | u :: v :: rest, h => by
      simp only [IsPath] at h
      have ih := isPath_map S g (v :: rest) h.2
      show S _ ∧ IsPath G M S ((v :: rest).map (M.mul g))
      exact ⟨by rw [translate]; exact h.1, ih⟩

theorem pathBetween_map (S : G → Prop) (g : G) {x y : G} {p : List G}
    (h : PathBetween G M S x y p) : PathBetween G M S (M.mul g x) (M.mul g y) (p.map (M.mul g)) := by
  obtain ⟨hp, hx, hy⟩ := h
  refine ⟨isPath_map M S g p hp, ?_, ?_⟩
  · rw [List.head?_map, hx]; rfl
  · rw [List.getLast?_map, hy]; rfl

end Paths

section Part1
variable {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat)

theorem tstep (hH : IsSubgroup G M H) {h0 h1 : G} {m : Nat} (hh0 : H h0) (hh1 : H h1)
    (hr : Reach M S h0 h1 m) (hm : m ≤ 2 * k + 1) :
    Reach M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) h0 h1 1 := by
  refine reach_single M ⟨hH.2.1 _ _ (hH.2.2 _ hh0) hh1, ?_⟩
  refine (distLe_iff M S _ _ _).2 ⟨m, hm, ?_⟩
  have := reach_map M (M.inv h0) hr
  rwa [M.inv_mul_cancel] at this

theorem qc_aux (hS : ∀ s, S s → S (M.inv s)) (hH : IsSubgroup G M H) :
    ∀ (rest : List G) (u h0 : G), IsPath G M S (u :: rest) →
    (∀ v ∈ u :: rest, ∃ h, H h ∧ DistLe G M S v h k) → H h0 →
    (∃ m, m ≤ k ∧ Reach M S h0 u m) → ∀ y, (u :: rest).getLast? = some y → H y → rest ≠ [] →
    Reach M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) h0 y rest.length
  | [], _, _, _, _, _, _, _, _, _, hne => absurd rfl hne
  | v :: rest', u, h0, hp, hclose, hh0, ⟨m, hm, hr⟩, y, hy, hHy, _ => by
      simp only [IsPath] at hp
      rw [List.getLast?_cons_cons] at hy
      have hr2 : Reach M S h0 v (m + 1) := reach_trans M hr (reach_single M hp.1)
      by_cases hr' : rest' = []
      · subst hr'
        simp at hy; subst hy
        exact tstep M S H k hH hh0 hHy hr2 (by omega)
      · obtain ⟨h1, hh1, hd1⟩ := hclose v (by simp)
        obtain ⟨m1, hm1, hr1⟩ := (distLe_iff M S _ _ _).1 hd1
        have t1 := tstep M S H k hH hh0 hh1 (reach_trans M hr2 hr1) (by omega)
        have ih := qc_aux hS hH rest' v h1 hp.2 (fun w hw => hclose w (List.mem_cons_of_mem _ hw))
          hh1 ⟨m1, hm1, reach_symm M hS hr1⟩ y hy hHy hr'
        have := reach_trans M t1 ih
        simpa [Nat.add_comm] using this

theorem part1a (hS : ∀ s, S s → S (M.inv s)) (hH : IsSubgroup G M H)
    (hq : IsQuasiconvex G M S H k) : ∀ h p, H h → IsGeodesic G M S M.one h p →
    DistLe G M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) M.one h (p.length - 1) := by
  intro h p hh hgeo
  have hclose := hq M.one h p hH.1 hh hgeo
  obtain ⟨⟨hp, hx, hy⟩, _⟩ := hgeo
  rcases p with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp [IsPath] at hp
  · simp at hx hy; subst hx; subst hy
    exact (distLe_iff M _ _ _ _).2 ⟨0, Nat.le_refl _, Reach.refl _⟩
  · simp at hx; subst hx
    have := qc_aux M S H k hS hH (v :: rest) M.one M.one hp hclose hH.1
      ⟨0, Nat.zero_le _, Reach.refl _⟩ h hy hh (List.cons_ne_nil _ _)
    exact (distLe_iff M _ _ _ _).2 ⟨_, by simp, this⟩

theorem tpath {x y : G} {m : Nat}
    (h : Reach M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) x y m) :
    ∃ n, n ≤ (2 * k + 1) * m ∧ Reach M S x y n := by
  induction h with
  | refl x => exact ⟨0, by simp, Reach.refl _⟩
  | @step x y z m hs _ ih =>
    obtain ⟨n1, hn1, hr1⟩ := (distLe_iff M S _ _ _).1 hs.2
    have hr1' := reach_map M x hr1
    rw [M.mul_one, mul_inv_mul_self] at hr1'
    obtain ⟨n2, hn2, hr2⟩ := ih
    refine ⟨n1 + n2, ?_, reach_trans M hr1' hr2⟩
    rw [Nat.mul_succ]
    generalize (2 * k + 1) * m = t at hn2 ⊢
    omega

theorem part1b : ∀ h m, DistLe G M (fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)) M.one h m →
    DistLe G M S M.one h ((2 * k + 1) * m) := by
  intro h m hd
  obtain ⟨m', hm', hr⟩ := (distLe_iff M _ _ _ _).1 hd
  obtain ⟨n, hn, hr'⟩ := tpath M S H k hr
  exact (distLe_iff M _ _ _ _).2 ⟨n, Nat.le_trans hn (Nat.mul_le_mul_left _ hm'), hr'⟩

theorem part1c (hq : IsQuasiconvex G M S H k) :
    ∀ g, IsQuasiconvex G M S (fun x => H (M.mul (M.inv g) x)) k := by
  intro g x y p hx hy hgeo v hv
  have hq' : IsGeodesic G M S (M.mul (M.inv g) x) (M.mul (M.inv g) y) (p.map (M.mul (M.inv g))) := by
    refine ⟨pathBetween_map M S (M.inv g) hgeo.1, ?_⟩
    intro q hq2
    have h2 := pathBetween_map M S g hq2
    rw [mul_inv_mul_self, mul_inv_mul_self] at h2
    have := hgeo.2 _ h2
    simpa using this
  obtain ⟨h, hh, hd⟩ := hq _ _ _ hx hy hq' (M.mul (M.inv g) v) (List.mem_map_of_mem hv)
  refine ⟨M.mul g h, ?_, ?_⟩
  · show H (M.mul (M.inv g) (M.mul g h))
    rw [inv_mul_self_mul]; exact hh
  · obtain ⟨m, hm, hr⟩ := (distLe_iff M S _ _ _).1 hd
    have := reach_map M g hr
    rw [mul_inv_mul_self] at this
    exact (distLe_iff M S _ _ _).2 ⟨m, hm, this⟩

end Part1

section Words

theorem invLetter_invLetter (x : Letter) : invLetter (invLetter x) = x := by cases x <;> rfl

theorem invLetter_ne (x : Letter) : x ≠ invLetter x := by cases x <;> simp [invLetter]

theorem invLetter_inj {x y : Letter} (h : invLetter x = invLetter y) : x = y := by
  cases x <;> cases y <;> simp [invLetter] at h ⊢

theorem red_cons_cons {x y : Letter} {r : List Letter} :
    isReduced (x :: y :: r) = true ↔ x ≠ invLetter y ∧ isReduced (y :: r) = true := by
  simp [isReduced]

theorem red_tail {x : Letter} {l : List Letter} (h : isReduced (x :: l) = true) :
    isReduced l = true := by
  cases l with
  | nil => rfl
  | cons y r => exact (red_cons_cons.1 h).2

theorem consRed_of_red {x : Letter} {l : List Letter} (h : isReduced (x :: l) = true) :
    consRed x l = x :: l := by
  cases l with
  | nil => rfl
  | cons y r => simp [consRed, (red_cons_cons.1 h).1]

theorem red_consRed (x : Letter) {w : List Letter} (hw : isReduced w = true) :
    isReduced (consRed x w) = true := by
  cases w with
  | nil => rfl
  | cons y r =>
    show isReduced (if x == invLetter y then r else x :: y :: r) = true
    split
    · exact red_tail hw
    · rename_i h
      rw [red_cons_cons]; exact ⟨by simpa using h, hw⟩

theorem cancel (x : Letter) {w : List Letter} (hw : isReduced w = true) :
    consRed (invLetter x) (consRed x w) = w := by
  cases w with
  | nil => simp [consRed]
  | cons y r =>
    by_cases hxy : x = invLetter y
    · subst hxy
      have e1 : consRed (invLetter y) (y :: r) = r := by simp [consRed]
      rw [e1, invLetter_invLetter]; exact consRed_of_red hw
    · simp [consRed, hxy]

theorem red_mulWord : ∀ (u v : List Letter), isReduced v = true → isReduced (mulWord u v) = true
  | [], _, h => h
  | x :: u, v, h => red_consRed x (red_mulWord u v h)

theorem consRed_mul (x : Letter) (r : List Letter) {w : List Letter} (hw : isReduced w = true) :
    mulWord (consRed x r) w = consRed x (mulWord r w) := by
  cases r with
  | nil => rfl
  | cons y r =>
    by_cases hxy : x = invLetter y
    · subst hxy
      have := cancel y (red_mulWord r w hw)
      simp only [consRed, beq_self_eq_true, if_true, mulWord]
      exact this.symm
    · simp [consRed, hxy, mulWord]

theorem assoc : ∀ (u v w : List Letter), isReduced w = true →
    mulWord (mulWord u v) w = mulWord u (mulWord v w)
  | [], _, _, _ => rfl
  | x :: u, v, w, hw => by
      simp only [mulWord]
      rw [consRed_mul x _ hw, assoc u v w hw]

theorem mul_nil : ∀ (u : List Letter), isReduced u = true → mulWord u [] = u
  | [], _ => rfl
  | x :: u, h => by
      simp only [mulWord]
      rw [mul_nil u (red_tail h), consRed_of_red h]

theorem red_invWord : ∀ (u : List Letter), isReduced (invWord u) = true
  | [] => rfl
  | x :: _ => red_mulWord _ _ rfl

theorem inv_mul_cancel' : ∀ (u : List Letter), isReduced u = true → mulWord (invWord u) u = []
  | [], _ => rfl
  | x :: u, h => by
      simp only [invWord]
      rw [assoc _ _ _ h]
      simp [mulWord, consRed]
      exact inv_mul_cancel' u (red_tail h)

theorem mul_inv_cancel' : ∀ (u : List Letter), isReduced u = true → mulWord u (invWord u) = []
  | [], _ => rfl
  | x :: u, h => by
      simp only [invWord, mulWord]
      rw [← assoc _ _ _ rfl, mul_inv_cancel' u (red_tail h)]
      simp [mulWord, consRed, invLetter_invLetter]

def F2M : GroupData F2 where
  one := ⟨[], rfl⟩
  mul u v := ⟨mulWord u.1 v.1, red_mulWord u.1 v.1 v.2⟩
  inv u := ⟨invWord u.1, red_invWord u.1⟩
  mul_assoc a b c := Subtype.ext (assoc a.1 b.1 c.1 c.2)
  one_mul a := Subtype.ext rfl
  mul_one a := Subtype.ext (mul_nil a.1 a.2)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel' a.1 a.2)
  mul_inv_cancel a := Subtype.ext (mul_inv_cancel' a.1 a.2)

theorem len_consRed (x : Letter) (w : List Letter) : (consRed x w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [consRed]
  | cons y r =>
    show (if x == invLetter y then r else x :: y :: r).length ≤ _
    split <;> simp <;> omega

theorem len_mulWord : ∀ (u v : List Letter), (mulWord u v).length ≤ u.length + v.length
  | [], _ => by simp [mulWord]
  | x :: u, v => by
      have := len_consRed x (mulWord u v)
      have := len_mulWord u v
      simp only [mulWord, List.length_cons]
      omega

theorem tri (u v w : F2) : f2Dist u w ≤ f2Dist u v + f2Dist v w := by
  show ((F2M.mul (F2M.inv u) w).val).length ≤ ((F2M.mul (F2M.inv u) v).val).length +
    ((F2M.mul (F2M.inv v) w).val).length
  rw [split3 F2M u v w]
  exact len_mulWord _ _

theorem dist_translate (g u v : F2) : f2Dist (F2M.mul g u) (F2M.mul g v) = f2Dist u v := by
  show ((F2M.mul (F2M.inv (F2M.mul g u)) (F2M.mul g v)).val).length =
    ((F2M.mul (F2M.inv u) v).val).length
  rw [translate]

theorem dist_one (a : F2) : f2Dist F2M.one a = a.val.length := rfl

theorem dist_self (u : F2) : f2Dist u u = 0 := by
  show ((F2M.mul (F2M.inv u) u).val).length = 0
  rw [F2M.inv_mul_cancel]; rfl

theorem gen_dist {u v : F2} (h : f2Gen (F2M.mul (F2M.inv u) v)) : f2Dist u v = 1 := by
  show ((F2M.mul (F2M.inv u) v).val).length = 1
  rcases h with h | h | h | h <;> rw [h] <;> rfl

theorem dist_le_of_reach {u v : F2} {m : Nat} (h : Reach F2M f2Gen u v m) : f2Dist u v ≤ m := by
  induction h with
  | refl x => simp [dist_self]
  | @step x y z n hs _ ih =>
    have := tri x y z
    rw [gen_dist hs] at this
    omega

theorem reach_word : ∀ (w : List Letter) (hw : isReduced w = true) (u : F2),
    Reach F2M f2Gen u (F2M.mul u ⟨w, hw⟩) w.length
  | [], hw, u => by
      have : F2M.mul u ⟨[], hw⟩ = u := F2M.mul_one u
      rw [this]; exact Reach.refl _
  | x :: w, hw, u => by
      have hw' := red_tail hw
      have e : F2M.mul u ⟨x :: w, hw⟩ = F2M.mul (F2M.mul u ⟨[x], rfl⟩) ⟨w, hw'⟩ := by
        rw [F2M.mul_assoc]; congr 1; apply Subtype.ext
        show x :: w = mulWord [x] w
        simp [mulWord, consRed_of_red hw]
      rw [e]
      have := reach_word w hw' (F2M.mul u ⟨[x], rfl⟩)
      have hs : f2Gen (F2M.mul (F2M.inv u) (F2M.mul u ⟨[x], rfl⟩)) := by
        rw [inv_mul_self_mul]; cases x <;> simp [f2Gen]
      exact Reach.step hs this

theorem distLe_f2 (u v : F2) (n : Nat) : DistLe F2 F2M f2Gen u v n ↔ f2Dist u v ≤ n := by
  rw [distLe_iff]
  constructor
  · rintro ⟨m, hm, hr⟩; exact Nat.le_trans (dist_le_of_reach hr) hm
  · intro h
    refine ⟨f2Dist u v, h, ?_⟩
    have h2 : Reach F2M f2Gen u (F2M.mul u (F2M.mul (F2M.inv u) v))
        (F2M.mul (F2M.inv u) v).1.length :=
      reach_word (F2M.mul (F2M.inv u) v).1 (F2M.mul (F2M.inv u) v).2 u
    rw [mul_inv_mul_self] at h2
    exact h2

def lcp : List Letter → List Letter → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v => if x = y then lcp u v + 1 else 0

theorem lenB : ∀ (z w : List Letter), isReduced z = true → isReduced w = true →
    (∀ x y, z.head? = some x → w.head? = some y → x ≠ y) →
    (mulWord (invWord z) w).length = z.length + w.length
  | [], w, _, _, _ => by simp [invWord, mulWord]
  | x :: z, w, hz, hw, hne => by
      have hw2 : isReduced (invLetter x :: w) = true := by
        cases w with
        | nil => rfl
        | cons y r =>
          rw [red_cons_cons]
          refine ⟨fun h => hne x y rfl rfl (invLetter_inj h), hw⟩
      have step : mulWord (invWord (x :: z)) w = mulWord (invWord z) (invLetter x :: w) := by
        simp only [invWord]
        rw [assoc _ _ _ hw]
        congr 1
        show consRed (invLetter x) w = _
        exact consRed_of_red hw2
      rw [step, lenB z (invLetter x :: w) (red_tail hz) hw2 ?_]
      · simp; omega
      · intro a b ha hb
        simp at hb; subst hb
        cases z with
        | nil => simp at ha
        | cons c z' =>
          simp at ha; subst ha
          intro hc; subst hc
          exact (red_cons_cons.1 hz).1 (invLetter_invLetter x).symm

theorem dist_lcp : ∀ (z w : List Letter), isReduced z = true → isReduced w = true →
    (mulWord (invWord z) w).length + 2 * lcp z w = z.length + w.length
  | [], w, _, _ => by simp [invWord, mulWord, lcp]
  | x :: z, [], hz, hw => by
      rw [lenB (x :: z) [] hz hw (by intro a b _ hb; simp at hb)]; simp [lcp]
  | x :: z, y :: w, hz, hw => by
      by_cases hxy : x = y
      · subst hxy
        have e : mulWord (invWord (x :: z)) (x :: w) = mulWord (invWord z) w := by
          simp only [invWord]; rw [assoc _ _ _ hw]; simp [mulWord, consRed]
        rw [e]
        have := dist_lcp z w (red_tail hz) (red_tail hw)
        simp [lcp]; omega
      · rw [lenB (x :: z) (y :: w) hz hw (by intro a b ha hb; simp at ha hb; subst ha; subst hb; exact hxy)]
        simp [lcp, hxy]

theorem dist_lcp' (a b : F2) : f2Dist a b + 2 * lcp a.1 b.1 = a.1.length + b.1.length :=
  dist_lcp a.1 b.1 a.2 b.2

theorem lcp_ultra : ∀ (a b c : List Letter), lcp a b ≤ lcp b c ∨ lcp a c ≤ lcp b c
  | [], _, _ => by simp [lcp]
  | _ :: _, [], _ => by simp [lcp]
  | _ :: _, _ :: _, [] => by simp [lcp]
  | x :: a, y :: b, z :: c => by
      have ih := lcp_ultra a b c
      by_cases hxy : x = y
      · subst hxy
        by_cases hxz : x = z
        · subst hxz; simp [lcp] <;> omega
        · right; simp [lcp, hxz]
      · left; simp [lcp, hxy]

theorem fp1 (a b c : F2) : f2Dist F2M.one a + f2Dist b c ≤
    max (f2Dist F2M.one b + f2Dist a c) (f2Dist F2M.one c + f2Dist a b) := by
  rw [dist_one, dist_one, dist_one]
  have h1 := dist_lcp' a b
  have h2 := dist_lcp' a c
  have h3 := dist_lcp' b c
  have u := lcp_ultra a.1 b.1 c.1
  omega

theorem four_point (x y z w : F2) : f2Dist x y + f2Dist z w ≤
    max (f2Dist x z + f2Dist y w) (f2Dist x w + f2Dist y z) := by
  have tr : ∀ u v : F2, f2Dist u v = f2Dist (F2M.mul (F2M.inv x) u) (F2M.mul (F2M.inv x) v) :=
    fun u v => (dist_translate _ _ _).symm
  rw [tr x y, tr z w, tr x z, tr y w, tr x w, tr y z, F2M.inv_mul_cancel]
  exact fp1 _ _ _

theorem mem_consRed {l x : Letter} {w : List Letter} (h : l ∈ consRed x w) : l = x ∨ l ∈ w := by
  cases w with
  | nil => simp [consRed] at h; exact Or.inl h
  | cons y r =>
    change l ∈ (if x == invLetter y then r else x :: y :: r) at h
    split at h
    · exact Or.inr (List.mem_cons_of_mem _ h)
    · simpa using h

theorem mem_mulWord : ∀ (u v : List Letter) (l : Letter), l ∈ mulWord u v → l ∈ u ∨ l ∈ v
  | [], _, _, h => Or.inr h
  | x :: u, v, l, h => by
      rcases mem_consRed h with h | h
      · exact Or.inl (by simp [h])
      · rcases mem_mulWord u v l h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem mem_invWord : ∀ (u : List Letter) (l : Letter), l ∈ invWord u → ∃ d ∈ u, l = invLetter d
  | [], _, h => by simp [invWord] at h
  | x :: u, l, h => by
      rcases mem_mulWord _ _ _ h with h | h
      · obtain ⟨d, hd, e⟩ := mem_invWord u l h
        exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
      · simp at h; exact ⟨x, by simp, h⟩

def InA (u : List Letter) : Prop := ∀ c ∈ u, c = .a ∨ c = .aInv

theorem inA_mul {u v : List Letter} (hu : InA u) (hv : InA v) : InA (mulWord u v) := by
  intro c hc
  rcases mem_mulWord u v c hc with h | h
  · exact hu c h
  · exact hv c h

theorem aSub_sub : IsSubgroup F2 F2M aSubgroup := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    change c ∈ ([] : List Letter) at hc
    simp at hc
  · intro a b ha hb
    exact inA_mul ha hb
  · intro a ha c hc
    obtain ⟨d, hd, e⟩ := mem_invWord a.1 c hc
    subst e
    rcases ha d hd with rfl | rfl
    · right; rfl
    · left; rfl

def lw : Letter → Int
  | .a => 1
  | .aInv => -1
  | .b => 0
  | .bInv => 0

def phi : List Letter → Int
  | [] => 0
  | x :: u => lw x + phi u

theorem phi_consRed (x : Letter) (w : List Letter) : phi (consRed x w) = lw x + phi w := by
  cases w with
  | nil => simp [consRed, phi]
  | cons y r =>
    show phi (if x == invLetter y then r else x :: y :: r) = _
    split
    · rename_i h
      have : x = invLetter y := by simpa using h
      subst this
      cases y <;> simp [phi, lw, invLetter] <;> omega
    · simp [phi]

theorem phi_mul : ∀ (u v : List Letter), phi (mulWord u v) = phi u + phi v
  | [], v => by simp [mulWord, phi]
  | x :: u, v => by
      simp only [mulWord, phi_consRed, phi_mul u v, phi]
      omega

theorem sign_lem : ∀ (u : List Letter) (x : Letter), isReduced (x :: u) = true →
    InA (x :: u) → (x = .a → 0 < phi (x :: u)) ∧ (x = .aInv → phi (x :: u) < 0)
  | [], x, _, _ => by
      constructor <;> intro h <;> subst h <;> simp [phi, lw]
  | y :: r, x, hr, hA => by
      have hxy := (red_cons_cons.1 hr).1
      have ih := sign_lem r y (red_cons_cons.1 hr).2 (fun c hc => hA c (List.mem_cons_of_mem _ hc))
      have hx := hA x (by simp)
      have hy := hA y (by simp)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [invLetter] at hxy <;> simp [phi, lw] at ih ⊢ <;> omega

theorem inj_lem : ∀ (u v : List Letter), isReduced u = true → isReduced v = true →
    InA u → InA v → phi u = phi v → u = v
  | [], [], _, _, _, _, _ => rfl
  | [], y :: v, _, hv, _, hB, he => by
      have h0 : phi [] = 0 := rfl
      rcases hB y (by simp) with rfl | rfl
      · have := (sign_lem v _ hv hB).1 rfl; omega
      · have := (sign_lem v _ hv hB).2 rfl; omega
  | x :: u, [], hu, _, hA, _, he => by
      have h0 : phi [] = 0 := rfl
      rcases hA x (by simp) with rfl | rfl
      · have := (sign_lem u _ hu hA).1 rfl; omega
      · have := (sign_lem u _ hu hA).2 rfl; omega
  | x :: u, y :: v, hu, hv, hA, hB, he => by
      by_cases hxy : x = y
      · subst hxy
        have he' : phi u = phi v := by simp [phi] at he; exact he
        exact congrArg (x :: ·) (inj_lem u v (red_tail hu) (red_tail hv)
          (fun c hc => hA c (List.mem_cons_of_mem _ hc))
          (fun c hc => hB c (List.mem_cons_of_mem _ hc)) he')
      · rcases hA x (by simp) with rfl | rfl <;> rcases hB y (by simp) with rfl | rfl
        · exact absurd rfl hxy
        · have h1 := (sign_lem u _ hu hA).1 rfl
          have h2 := (sign_lem v _ hv hB).2 rfl
          omega
        · have h1 := (sign_lem u _ hu hA).2 rfl
          have h2 := (sign_lem v _ hv hB).1 rfl
          omega
        · exact absurd rfl hxy

theorem comm_a : ∀ x y : F2, aSubgroup x → aSubgroup y → F2M.mul x y = F2M.mul y x := by
  intro x y hx hy
  apply Subtype.ext
  show mulWord x.1 y.1 = mulWord y.1 x.1
  exact inj_lem _ _ (red_mulWord _ _ y.2) (red_mulWord _ _ x.2) (inA_mul hx hy) (inA_mul hy hx)
    (by rw [phi_mul, phi_mul]; omega)

theorem path_split : ∀ (p : List F2) (x y v : F2), IsPath F2 F2M f2Gen p → p.head? = some x →
    p.getLast? = some y → v ∈ p → f2Dist x v + f2Dist v y ≤ p.length - 1
  | [], _, _, _, h, _, _, _ => by simp [IsPath] at h
  | [u], x, y, v, _, hx, hy, hv => by
      simp at hx hy hv; subst hx; subst hy; subst hv; simp [dist_self]
  | u :: w :: rest, x, y, v, hp, hx, hy, hv => by
      simp at hx; subst hx
      have hfull := dist_le_of_reach (reach_of_isPath F2M f2Gen _ u y hp rfl hy)
      have hp' := hp
      simp only [IsPath] at hp'
      have hy' := hy
      rw [List.getLast?_cons_cons] at hy'
      rcases List.mem_cons.1 hv with rfl | hv'
      · rw [dist_self]; omega
      · have ih := path_split (w :: rest) w y v hp'.2 rfl hy' hv'
        have t2 := tri u w v
        rw [gen_dist hp'.1] at t2
        simp only [List.length_cons] at ih ⊢
        omega

theorem lcp_le : ∀ (u w : List Letter), lcp u w ≤ u.length
  | [], _ => by simp [lcp]
  | _ :: _, [] => by simp [lcp]
  | x :: u, y :: w => by
      have := lcp_le u w
      by_cases h : x = y
      · simp [lcp, h]; omega
      · simp [lcp, h]

theorem lcp_prefix : ∀ (u w : List Letter), u.length ≤ lcp u w → ∀ l ∈ u, l ∈ w
  | [], _, _, l, hl => by simp at hl
  | _ :: _, [], h, _, _ => by simp [lcp] at h
  | x :: u, y :: w, h, l, hl => by
      by_cases hxy : x = y
      · subst hxy
        simp [lcp] at h
        rcases List.mem_cons.1 hl with rfl | hl'
        · simp
        · exact List.mem_cons_of_mem _ (lcp_prefix u w (by omega) l hl')
      · simp [lcp, hxy] at h

theorem qc0 : IsQuasiconvex F2 F2M f2Gen aSubgroup 0 := by
  intro x y p hx hy hgeo v hv
  refine ⟨v, ?_, (distLe_f2 v v 0).2 (by simp [dist_self])⟩
  have h1 := path_split p x y v hgeo.1.1 hgeo.1.2.1 hgeo.1.2.2 hv
  have hr : Reach F2M f2Gen x y (f2Dist x y) := by
    obtain ⟨m, hm, hr⟩ := (distLe_iff F2M f2Gen x y _).1 ((distLe_f2 x y _).2 (Nat.le_refl _))
    have := dist_le_of_reach hr
    have e : m = f2Dist x y := by omega
    rw [← e]; exact hr
  obtain ⟨q, hq, hlen⟩ := path_of_reach F2M f2Gen hr
  have h2 := hgeo.2 q hq
  have tr : ∀ u w : F2, f2Dist u w = f2Dist (F2M.mul (F2M.inv x) u) (F2M.mul (F2M.inv x) w) :=
    fun u w => (dist_translate _ _ _).symm
  rw [tr x v, tr v y, F2M.inv_mul_cancel, dist_one] at h1
  rw [tr x y, F2M.inv_mul_cancel, dist_one] at hlen
  have hac := dist_lcp' (F2M.mul (F2M.inv x) v) (F2M.mul (F2M.inv x) y)
  have hle := lcp_le (F2M.mul (F2M.inv x) v).1 (F2M.mul (F2M.inv x) y).1
  have hpre := lcp_prefix (F2M.mul (F2M.inv x) v).1 (F2M.mul (F2M.inv x) y).1 (by omega)
  have hc : aSubgroup (F2M.mul (F2M.inv x) y) := aSub_sub.2.1 _ _ (aSub_sub.2.2 _ hx) hy
  have ha : aSubgroup (F2M.mul (F2M.inv x) v) := fun l hl => hc l (hpre l hl)
  have := aSub_sub.2.1 _ _ hx ha
  rwa [mul_inv_mul_self] at this

theorem edge : ∀ (u : List Letter) (s : Letter), isReduced u = true →
    mulWord u [s] = u ++ [s] ∨ u = mulWord u [s] ++ [invLetter s]
  | [], _, _ => Or.inl rfl
  | x :: u, s, hu => by
      simp only [mulWord]
      rcases edge u s (red_tail hu) with h | h
      · rw [h]
        cases u with
        | nil =>
          by_cases hxs : x = invLetter s
          · right; subst hxs; simp [consRed]
          · left; simp [consRed, hxs]
        | cons y r =>
          left
          have := (red_cons_cons.1 hu).1
          simp [consRed, this]
      · right
        generalize hm : mulWord u [s] = m at h ⊢
        cases m with
        | nil => subst h; rfl
        | cons y r =>
          subst h
          have hu' : isReduced (x :: y :: (r ++ [invLetter s])) = true := hu
          have := (red_cons_cons.1 hu').1
          simp [consRed, this]

theorem cut (S : F2 → Prop) (hS : ∀ w, S w → ∃ s, w.val = [s]) (F : List Letter → Option Letter)
    (hF : ∀ l s, F l ≠ none → F (l ++ [s]) = F l) :
    ∀ (p : List F2), IsPath F2 F2M S p → ∀ x y, p.head? = some x → p.getLast? = some y →
    (∀ v ∈ p, F v.val ≠ none) → F y.val = F x.val
  | [], h, _, _, _, _, _ => by simp [IsPath] at h
  | [u], _, x, y, hx, hy, _ => by simp at hx hy; subst hx; subst hy; rfl
  | u :: w :: rest, hp, x, y, hx, hy, hall => by
      simp at hx; subst hx
      simp only [IsPath] at hp
      rw [List.getLast?_cons_cons] at hy
      have ih := cut S hS F hF (w :: rest) hp.2 w y rfl hy
        (fun v hv => hall v (List.mem_cons_of_mem _ hv))
      rw [ih]
      obtain ⟨s, hs⟩ := hS _ hp.1
      have hw : w.val = mulWord u.val [s] := by
        rw [← hs]; exact congrArg Subtype.val (mul_inv_mul_self F2M u w).symm
      have hu_ne : F u.val ≠ none := hall u (by simp)
      have hw_ne : F w.val ≠ none := hall w (by simp)
      rcases edge u.val s u.2 with h | h
      · rw [hw, h, hF _ _ hu_ne]
      · rw [← hw] at h
        rw [h, hF _ _ hw_ne]

def fna : List Letter → Option Letter
  | [] => none
  | x :: u => if x = .a ∨ x = .aInv then fna u else some x

theorem fna_app : ∀ (l : List Letter) (s : Letter), fna l ≠ none → fna (l ++ [s]) = fna l
  | [], _, h => absurd rfl h
  | x :: l, s, h => by
      cases x <;> simp [fna] at h ⊢ <;> exact fna_app l s h

theorem fna_none : ∀ (l : List Letter), fna l = none → ∀ c ∈ l, c = .a ∨ c = .aInv
  | [], _, c, hc => by simp at hc
  | x :: l, h, c, hc => by
      cases x <;> simp [fna] at h
      all_goals
        rcases List.mem_cons.1 hc with rfl | hc'
        · simp
        · exact fna_none l h c hc'

theorem fna_pre : ∀ (h l : List Letter), InA h → fna (h ++ l) = fna l
  | [], _, _ => rfl
  | x :: h, l, hA => by
      have ih := fna_pre h l (fun c hc => hA c (List.mem_cons_of_mem _ hc))
      rcases hA x (by simp) with rfl | rfl <;> simp [fna, ih]

theorem head_app (l : List Letter) (s : Letter) (h : l.head? ≠ none) : (l ++ [s]).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => rfl

theorem lemA : ∀ (u v : List Letter), isReduced (u ++ v) = true → mulWord u v = u ++ v
  | [], _, _ => rfl
  | x :: u, v, h => by
      simp only [mulWord]
      rw [lemA u v (red_tail h)]
      exact consRed_of_red h

theorem redApp : ∀ (h w : List Letter), isReduced h = true → InA h → isReduced w = true →
    (∀ d, w.head? = some d → d = .b ∨ d = .bInv) → isReduced (h ++ w) = true
  | [], _, _, _, hw, _ => hw
  | x :: t, w, hh, hA, hw, hd => by
      have ih := redApp t w (red_tail hh) (fun c hc => hA c (List.mem_cons_of_mem _ hc)) hw hd
      cases t with
      | nil =>
        cases w with
        | nil => rfl
        | cons d r =>
          show isReduced (x :: d :: r) = true
          rw [red_cons_cons]
          refine ⟨?_, hw⟩
          rcases hA x (by simp) with rfl | rfl <;> rcases hd d rfl with rfl | rfl <;> simp [invLetter]
      | cons y t' =>
        show isReduced (x :: y :: (t' ++ w)) = true
        rw [red_cons_cons]
        exact ⟨(red_cons_cons.1 hh).1, ih⟩

theorem red_rep (x : Letter) : ∀ n, isReduced (List.replicate n x) = true
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show isReduced (x :: x :: List.replicate n x) = true
      exact red_cons_cons.2 ⟨invLetter_ne x, red_rep x (n + 1)⟩

theorem rep_mul (x : Letter) : ∀ n m, mulWord (List.replicate n x) (List.replicate m x) =
    List.replicate (n + m) x
  | 0, m => by simp [mulWord]
  | n + 1, m => by
      show consRed x (mulWord (List.replicate n x) (List.replicate m x)) = _
      rw [rep_mul x n m, consRed_of_red (red_rep x (n + m + 1)), Nat.add_right_comm]
      rfl

def fr (c : Letter) (i : Nat) : F2 := ⟨List.replicate (i + 1) c, red_rep c (i + 1)⟩

def gl (c : Letter) : F2 := ⟨[c], rfl⟩

theorem fr_succ (c : Letter) (i : Nat) : fr c (i + 1) = F2M.mul (fr c i) (gl c) := by
  apply Subtype.ext
  show List.replicate (i + 1 + 1) c = mulWord (List.replicate (i + 1) c) (List.replicate 1 c)
  rw [rep_mul]

theorem path_fr (S P : F2 → Prop) (c : Letter) (hS : S (gl c)) (hP : ∀ i, P (fr c i)) :
    ∀ i, ∃ p, PathBetween F2 F2M S (fr c i) (fr c (i + 1)) p ∧ ∀ v ∈ p, P v := by
  intro i
  refine ⟨[fr c i, fr c (i + 1)], ⟨?_, rfl, rfl⟩, ?_⟩
  · show S (F2M.mul (F2M.inv (fr c i)) (fr c (i + 1))) ∧ True
    rw [fr_succ, inv_mul_self_mul]; exact ⟨hS, trivial⟩
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl
    · exact hP i
    · exact hP (i + 1)

theorem mulA {h : List Letter} (hh : isReduced h = true) (hA : InA h) (c : Letter)
    (hc : c = .b ∨ c = .bInv) (n : Nat) :
    mulWord h (List.replicate (n + 1) c) = h ++ List.replicate (n + 1) c :=
  lemA _ _ (redApp _ _ hh hA (red_rep c (n + 1)) (by
    intro d hd; change some c = some d at hd; injection hd with hd; rw [← hd]; exact hc))

theorem fr_distinct (c : Letter) (hc : c = .b ∨ c = .bInv) (i j : Nat) (hij : i ≠ j) :
    ¬ aSubgroup (F2M.mul (fr c i) (F2M.inv (fr c j))) := by
  intro hH
  have e : (fr c i).val = mulWord (F2M.mul (fr c i) (F2M.inv (fr c j))).val (fr c j).val :=
    congrArg Subtype.val (mul_inv_mul F2M (fr c i) (fr c j)).symm
  have e2 := mulA (F2M.mul (fr c i) (F2M.inv (fr c j))).2 hH c hc j
  change List.replicate (i + 1) c = mulWord _ (List.replicate (j + 1) c) at e
  rw [e2] at e
  have hA : InA (F2M.mul (fr c i) (F2M.inv (fr c j))).val := hH
  generalize (F2M.mul (fr c i) (F2M.inv (fr c j))).val = t at e hA
  cases t with
  | nil =>
    have := congrArg List.length e
    simp at this; omega
  | cons d t =>
    have h1 := congrArg List.head? e
    change some c = some d at h1
    injection h1 with h1
    rcases hA d (by simp) with h | h <;> rcases hc with h' | h' <;> rw [← h1, h'] at h <;> cases h

theorem not_inA_fr (c : Letter) (hc : c = .b ∨ c = .bInv) (i : Nat) : ¬ aSubgroup (fr c i) := by
  intro h
  have := h c (by simp [fr])
  rcases hc with rfl | rfl <;> simp at this

theorem fna_x {x : F2} {c : Letter} (hc : c = .b ∨ c = .bInv)
    (hx : aSubgroup (F2M.mul x (F2M.inv (fr c 0)))) : fna x.val = some c := by
  have e : x.val = mulWord (F2M.mul x (F2M.inv (fr c 0))).val (fr c 0).val :=
    congrArg Subtype.val (mul_inv_mul F2M x (fr c 0)).symm
  change x.val = mulWord _ (List.replicate (0 + 1) c) at e
  rw [mulA (F2M.mul x (F2M.inv (fr c 0))).2 hx c hc 0] at e
  rw [e, fna_pre _ _ hx]
  rcases hc with rfl | rfl <;> rfl

theorem codim1 : IsCodimOne F2 F2M f2Gen aSubgroup := by
  have hb : Letter.b = .b ∨ Letter.b = .bInv := Or.inl rfl
  have hbi : Letter.bInv = .b ∨ Letter.bInv = .bInv := Or.inr rfl
  have nc : ∀ c, (c = .b ∨ c = .bInv) → ∀ i, ¬ InCosetSet F2 F2M aSubgroup [F2M.one] (fr c i) :=
    fun c hc i h => not_inA_fr c hc i ((inCoset_one F2M _ _).1 h)
  refine ⟨[F2M.one], fr .b, fr .bInv, nc _ hb, nc _ hbi, fr_distinct _ hb, fr_distinct _ hbi,
    path_fr _ _ _ (by simp [f2Gen, gl]) (nc _ hb), path_fr _ _ _ (by simp [f2Gen, gl]) (nc _ hbi), ?_⟩
  intro x y p hx hy hp
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ v ∈ p, fna v.val ≠ none := by
    intro v hv hn
    exact hne ⟨v, hv, (inCoset_one F2M _ _).2 (fna_none _ hn)⟩
  have := cut f2Gen (by
      intro w hw
      rcases hw with h | h | h | h <;> exact ⟨_, h⟩) fna fna_app p hp.1 x y hp.2.1 hp.2.2 hall
  rw [fna_x hb hx, fna_x hbi hy] at this
  simp at this

theorem codim2 : IsCodimOne F2 F2M aGen (fun x => x = F2M.one) := by
  have nc : ∀ c i, ¬ InCosetSet F2 F2M (fun x => x = F2M.one) [F2M.one] (fr c i) := by
    intro c i h
    have h2 := congrArg Subtype.val ((inCoset_one F2M (fun x : F2 => x = F2M.one) (fr c i)).1 h)
    change List.replicate (i + 1) c = [] at h2
    simp at h2
  have dist : ∀ c i j, i ≠ j → ¬ (F2M.mul (fr c i) (F2M.inv (fr c j)) = F2M.one) := by
    intro c i j hij h
    have h2 := congrArg (fun z : F2 => z.val.length) (eq_of_mul_inv F2M h)
    simp [fr] at h2
    exact hij h2
  refine ⟨[F2M.one], fr .a, fr .aInv, nc _, nc _, dist _, dist _,
    path_fr _ _ _ (by simp [aGen, gl]) (nc _), path_fr _ _ _ (by simp [aGen, gl]) (nc _), ?_⟩
  intro x y p hx hy hp
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ v ∈ p, v.val.head? ≠ none := by
    intro v hv hn
    apply hne
    refine ⟨v, hv, (inCoset_one F2M (fun x : F2 => x = F2M.one) v).2 ?_⟩
    apply Subtype.ext
    show v.val = ([] : List Letter)
    simpa using hn
  have := cut aGen (by
      intro w hw
      rcases hw with h | h <;> exact ⟨_, h⟩) List.head? head_app p hp.1 x y hp.2.1 hp.2.2 hall
  rw [eq_of_mul_inv F2M hx, eq_of_mul_inv F2M hy] at this
  simp [fr] at this

end Words

end OMA.P_mo_282926

theorem OMA.solution : type_of% @OMA.S_mo_282926.main := by
  refine ⟨?_, OMA.P_mo_282926.F2M, rfl, fun _ _ => rfl, fun _ => rfl, OMA.P_mo_282926.distLe_f2,
    OMA.P_mo_282926.four_point, OMA.P_mo_282926.aSub_sub, OMA.P_mo_282926.qc0,
    OMA.P_mo_282926.codim1, OMA.P_mo_282926.comm_a, OMA.P_mo_282926.codim2⟩
  intro G M S H k hS hH hq
  exact ⟨OMA.P_mo_282926.part1a M S H k hS hH hq, OMA.P_mo_282926.part1b M S H k,
    OMA.P_mo_282926.part1c M S H k hq⟩
