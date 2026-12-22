import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/- Credit: Astra 6.3 Medium.

For context see Robertson, Seymour and Thomas, Permanents, Pfaffian
orientations, and even directed circuits, (6.6) and (6.7).
https://thomas.math.gatech.edu/PAP/even.pdf

Here is a direct matching-sign argument that works for any nonempty
interior. Contract its diagonal matching. Brace expansion in the two
directions gives each interior vertex at least two incoming original
rows and two outgoing original columns, by directed paths through the
interior. One resulting row-column pair must be a Heawood nonedge.

Take a shortest transfer joining such a nonedge, where an endpoint may
already lie on the model path of its row or column. Any model path met
internally must join a neighbour of the destination to a neighbour of
the source, by minimality. At most one such path can be met: two would
give a four-cycle or a shorter transfer. Extend the transfer back to the
original endpoints, then remove repetitions.

Label the nonedge (0,0) and the one possible conflicting edge (1,1).
The six explicit matchings below include two using the new connection
and avoiding the conflict. They lift to actual matchings by inserting
the corresponding subdivision paths. Their edge-weight products agree
in two groups of three, whereas the products of their signs disagree.
-/


open Finset Equiv
open scoped Classical

namespace FanoTransfer

abbrev F := Fin 7
abbrev U (T : Type) := F ⊕ T

variable {T K : Type} {D : U T → U T → Prop}

def route (D : U T → U T → Prop) (x z : U T) (l : List T) : Prop :=
  l.foldr (fun t rest x => D x (.inr t) ∧ rest (.inr t)) (fun x => D x z) x

def cost (w : U T → U T → ℤˣ) (x z : U T) (l : List T) : ℤˣ :=
  l.foldr (fun t rest x => (-1 : ℤˣ) * w x (.inr t) * rest (.inr t) / w (.inr t) (.inr t))
    (fun x => w x z) x

variable [Fintype K] [DecidableEq K]

def score (w : K → K → ℤˣ) (q : Perm K) : ℤˣ := Perm.sign q * ∏ i, w i (q i)

def signed (s : K → K → Prop) :=
  ∃ (w : K → K → ℤˣ) (c : ℤˣ), ∀ q : Perm K, (∀ i, s i (q i)) → score w q = c

lemma switch (w : K → K → ℤˣ) (q : Perm K) {x y z : K} (ne : x ≠ y)
    (qx : q x = z) (qy : q y = y) :
    score w (q * swap x y) = score w q * ((-1 : ℤˣ) * w x y * w y z / w y y / w x z) := by
  let r := q * swap x y
  have e : (∏ i, w i (r i)) / ∏ i, w i (q i) = w x y / w x z * (w y z / w y y) := by
    rw [← prod_div_distrib]
    have a : ({x,y} : Finset K) ⊆ univ := subset_univ _
    rw [← prod_subset a (fun i _ ni => by
      simp only [mem_insert,mem_singleton,not_or] at ni
      simp [r,swap_apply_of_ne_of_ne ni.1 ni.2])]
    simp [ne,r,qx,qy,div_mul_div_comm]
  unfold score
  rw [map_mul,Perm.sign_swap ne]
  have p := (div_eq_iff_eq_mul.mp e)
  change Perm.sign q * -1 * (∏ i, w i (r i)) = _
  rw [p]
  simp only [div_eq_mul_inv]
  ac_rfl

variable [Fintype T] [DecidableEq T]

lemma signed_relabel (s : K → K → Prop) (r c : U T ≃ K)
    (h : ∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ p : Perm K, (∀ j, s (p j) j) →
      Perm.sign p * ∏ j, w (p j) j = e) : signed (fun i j => s (r i) (c j)) := by
  obtain ⟨w,e,h⟩ := h
  refine ⟨fun i j => w (r i) (c j), e / Perm.sign (c.symm.trans r),fun q hq => ?_⟩
  let p : Perm K := c.symm.trans ((q⁻¹ : Perm (U T)).trans r)
  have eq (i) : p (c (q i)) = r i := by simp [p]
  have adm (j) : s (p j) j := by
    obtain ⟨i,rfl⟩ := (q.trans c).surjective j
    change s (p (c (q i))) (c (q i))
    rw [eq]
    exact hq i
  have wt : (∏ i, w (r i) (c (q i))) = ∏ j, w (p j) j :=
    Fintype.prod_equiv (q.trans c) _ _ (fun i => by simp [eq])
  have a := h p adm
  have signp : Perm.sign p = Perm.sign q * Perm.sign (c.symm.trans r) := by
    rw [show p = c.symm.trans ((q⁻¹ : Perm (U T)).trans r) from rfl, Perm.sign_trans_trans,
      Perm.sign_inv]
  unfold score
  rw [wt,eq_div_iff_mul_eq',← a,signp]
  ac_rfl


def owns (x : U T) (l : List T) (u : U T) := u = x ∨ ∃ t ∈ l, u = .inr t

lemma extend_route (w : U T → U T → ℤˣ) (z : U T) (l : List T)
    (nd : l.Nodup) (x : U T) (nx : ∀ t ∈ l, x ≠ .inr t) (d : route D x z l)
    (q : Perm (U T)) (qx : q x = z) (idle : ∀ t ∈ l, q (.inr t) = .inr t) :
    ∃ Q : Perm (U T), (∀ u, owns x l u → D u (Q u)) ∧
      (∀ u, ¬ owns x l u → Q u = q u) ∧
      score w Q = score w q * (cost w x z l / w x z) := by
  induction l generalizing x q with
  | nil =>
    refine ⟨q,?_,fun _ _ => rfl,by simp [cost]⟩
    intro u h
    have := show u = x by simpa [owns] using h
    rw [this,qx]
    exact d
  | cons t l ih =>
    obtain ⟨nt,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b⟩ : D x (.inr t) ∧ route D (.inr t) z l := d
    have ne := nx t (by simp)
    have qt := idle t (by simp)
    let p := q * swap x (.inr t)
    have px : p x = .inr t := by simp [p,qt]
    have pt : p (.inr t) = z := by simp [p,qx]
    have nt' (j) (hj : j ∈ l) : (Sum.inr t : U T) ≠ .inr j :=
      fun h => nt (Sum.inr.inj h ▸ hj)
    have idle' (j) (hj : j ∈ l) : p (.inr j) = .inr j := by
      rw [show p = q * swap x (.inr t) from rfl,Perm.mul_apply,
        swap_apply_of_ne_of_ne (nx j (by simp [hj])).symm (nt' j hj).symm]
      exact idle j (by simp [hj])
    obtain ⟨Q,ok,fix,sc⟩ := ih nd (.inr t) nt' b p pt idle'
    have own (u) : owns x (t::l) u ↔ u = x ∨ owns (.inr t) l u := by simp [owns]
    refine ⟨Q,?_,?_,?_⟩
    · intro u h
      rcases (own u).mp h with rfl|h
      · rw [fix _ (by rintro (h|⟨j,hj,h⟩); exact ne h; exact nx j (by simp [hj]) h),px]
        exact a
      exact ok _ h
    · intro u h
      rw [own,not_or] at h
      rw [fix _ h.2]
      exact congrArg q (swap_apply_of_ne_of_ne h.1 (fun e => h.2 (.inl e)))
    · rw [sc,show score w p = _ from switch w q ne qx qt]
      change _ = score w q * ((-1 * w x (.inr t) * cost w (.inr t) z l / w (.inr t) (.inr t)) /
        w x z)
      simp only [div_eq_mul_inv]
      conv => rhs; rw [← mul_one (score w q * _)]; rhs; rw [← mul_inv_cancel (w (.inr t) z)]
      simp only [mul_assoc,mul_left_comm,mul_comm]


def compatible (D : U T → U T → Prop) (L : F → F → List T) (p : Perm F) :=
  (∀ i, (L i (p i)).Nodup ∧ route D (.inl i) (.inl (p i)) (L i (p i))) ∧
  ∀ i j, i ≠ j → (L i (p i)).Disjoint (L j (p j))

lemma extend_family (w : U T → U T → ℤˣ) {L : F → F → List T} {p : Perm F}
    (ok : compatible D L p) (S : Finset F) (q : Perm (U T))
    (direct : ∀ i ∈ S, q (.inl i) = .inl (p i))
    (unused : ∀ i ∈ S, ∀ t ∈ L i (p i), q (.inr t) = .inr t)
    (done : ∀ u, (∀ i ∈ S, ¬ owns (.inl i) (L i (p i)) u) → D u (q u)) :
    ∃ Q : Perm (U T), (∀ u, D u (Q u)) ∧ score w Q = score w q *
      ∏ i ∈ S, cost w (.inl i) (.inl (p i)) (L i (p i)) / w (.inl i) (.inl (p i)) := by
  induction S using Finset.induction_on generalizing q with
  | empty => exact ⟨q,fun u => done u (by simp),by simp⟩
  | @insert i S ni ih =>
    obtain ⟨P,valid,fix,sc⟩ := extend_route w (.inl (p i)) _ (ok.1 i).1 (.inl i)
      (by simp) (ok.1 i).2 q (direct i (mem_insert_self _ _)) (unused i (mem_insert_self _ _))
    have dr (j) (hj : j ∈ S) : P (.inl j) = .inl (p j) := by
      have ne : j ≠ i := fun e => ni (e ▸ hj)
      rw [fix _ (by simp [owns,ne])]
      exact direct _ (mem_insert_of_mem hj)
    have un (j) (hj : j ∈ S) (t) (ht : t ∈ L j (p j)) : P (.inr t) = .inr t := by
      have ne : j ≠ i := fun e => ni (e ▸ hj)
      rw [fix _ (by simp [owns]; exact ok.2 j i ne ht)]
      exact unused _ (mem_insert_of_mem hj) _ ht
    have next' (u) (hu : ∀ j ∈ S, ¬ owns (.inl j) (L j (p j)) u) : D u (P u) := by
      by_cases h : owns (.inl i) (L i (p i)) u
      · exact valid u h
      rw [fix u h]
      exact done u (by simpa using And.intro h hu)
    obtain ⟨Q,ad,e⟩ := ih P dr un next'
    exact ⟨Q,ad,by rw [e,sc,prod_insert ni,mul_assoc]⟩

lemma coarse_sign (sg : signed D) (diag : ∀ t, D (.inr t) (.inr t)) (L : F → F → List T) :
    ∃ (W : F → F → ℤˣ) (c : ℤˣ), ∀ p : Perm F, compatible D L p →
      Perm.sign p * ∏ i, W i (p i) = c := by
  obtain ⟨w,c,h⟩ := sg
  let d := ∏ t, w (.inr t) (.inr t)
  refine ⟨fun i j => cost w (.inl i) (.inl j) (L i j),c / d,fun p ok => ?_⟩
  let q := Equiv.sumCongr p (1 : Perm T)
  have done (u) (hu : ∀ i ∈ (univ : Finset F), ¬ owns (.inl i) (L i (p i)) u) :
      D u (q u) := by
    cases u with
    | inl i => exact False.elim (hu i (mem_univ i) (.inl rfl))
    | inr t => exact diag t
  obtain ⟨Q,ad,e⟩ := extend_family w ok univ q (fun _ _ => rfl) (fun _ _ _ _ => rfl) done
  have base : score w q = Perm.sign p * ((∏ i, w (.inl i) (.inl (p i))) * d) := by
    unfold score q
    rw [Perm.sign_sumCongr,map_one,mul_one,Fintype.prod_sum_type]
    rfl
  rw [h Q ad,base,prod_div_distrib] at e
  rw [eq_div_iff_mul_eq',e,div_eq_mul_inv]
  generalize (∏ i, w (.inl i) (.inl (p i))) = x
  generalize (∏ i, cost w (.inl i) (.inl (p i)) (L i (p i))) = y
  calc
    _ = Perm.sign p * y * d * (x * x⁻¹) := by simp
    _ = _ := by ac_rfl


def board (i j : F) : Prop :=
  (i=0 ∧ j ∈ ({1,2,3} : Finset F)) ∨ (j=0 ∧ i ∈ ({1,2,3} : Finset F)) ∨
  (i ∈ ({1,2,3} : Finset F) ∧ (i=j ∨ i.val+3=j.val)) ∨
  (j ∈ ({1,2,3} : Finset F) ∧ j.val+3=i.val) ∨
  (4 ≤ i.val ∧ 4 ≤ j.val ∧ i ≠ j)

instance boardDec : DecidableRel board := fun i j => by unfold board; infer_instance

def trial : Fin 6 → Perm F
  | 0 => swap 5 6 * swap 1 4
  | 1 => swap 3 6 * swap 2 5 * swap 1 4
  | 2 => swap 5 6 * swap 4 6 * swap 0 2
  | 3 => swap 4 5 * swap 3 6 * swap 0 2
  | 4 => swap 5 6 * swap 4 5 * swap 0 3
  | 5 => swap 4 6 * swap 2 5 * swap 0 3

lemma trial_board : ∀ k i, (i = 0 ∧ trial k i = 0) ∨ board i (trial k i) := by decide

lemma trial_avoid : ∀ k, trial k 0 = 0 → trial k 1 ≠ 1 := by decide

lemma trial_sign : ∀ k : Fin 6, Perm.sign (trial k) = if k = 0 then 1 else -1 := by
  intro k
  fin_cases k <;> norm_num [trial,Perm.sign_swap'] <;> decide

lemma impossible (W : F → F → ℤˣ) (c : ℤˣ)
    (h : ∀ k, Perm.sign (trial k) * ∏ i, W i (trial k i) = c) : False := by
  let z (k : Fin 6) := ∏ i, W i (trial k i)
  have equal : z 0 * z 3 * z 5 = z 1 * z 2 * z 4 := by
    simp only [z,Fin.prod_univ_succ]
    change (W 0 0 * (W 1 4 * (W 2 2 * (W 3 3 * (W 4 1 * (W 5 6 * (W 6 5 * (1)))))))) * (W 0 2 * (W 1 1 * (W 2 0 * (W 3 6 * (W 4 5 * (W 5 4 * (W 6 3 * (1)))))))) * (W 0 3 * (W 1 1 * (W 2 5 * (W 3 0 * (W 4 6 * (W 5 2 * (W 6 4 * (1)))))))) =
      (W 0 0 * (W 1 4 * (W 2 5 * (W 3 6 * (W 4 1 * (W 5 2 * (W 6 3 * (1)))))))) * (W 0 2 * (W 1 1 * (W 2 0 * (W 3 3 * (W 4 5 * (W 5 6 * (W 6 4 * (1)))))))) * (W 0 3 * (W 1 1 * (W 2 2 * (W 3 0 * (W 4 6 * (W 5 4 * (W 6 5 * (1))))))))
    ac_rfl
  have a : z 0 = c := by
    have e := h 0
    rw [trial_sign,if_pos rfl,one_mul] at e
    exact e
  have b (k) (ne : k ≠ 0) : z k = -c := by
    have e := h k
    rw [trial_sign,if_neg ne,neg_one_mul] at e
    change -z k = c at e
    rw [← e,neg_neg]
  rw [a,b 3 (by decide),b 5 (by decide),b 1 (by decide),b 2 (by decide),
    b 4 (by decide)] at equal
  have e : c = -c := mul_right_cancel (mul_right_cancel equal)
  have n : (1 : ℤˣ) = -1 := mul_left_cancel (a:=c) (by rw [mul_one,mul_neg_one]; exact e)
  exact (by decide : (1:ℤˣ) ≠ -1) n


def inc (i j : F) : Prop := (j.val + 7 - i.val) % 7 ∈ ({0,1,3} : Finset ℕ)

instance incDec : DecidableRel inc := fun i j => by unfold inc; infer_instance

lemma unique_line : ∀ i j k l, inc i j → inc i l → inc k j → inc k l → i = k ∨ j = l := by
  decide

omit [Fintype T] [DecidableEq T] in
lemma join {x z : U T} {t : T} {L M : List T} (h : route D x (.inr t) L)
    (g : route D (.inr t) z M) : route D x z (L ++ t::M) := by
  induction L generalizing x with
  | nil => exact ⟨h,g⟩
  | cons u L ih =>
    obtain ⟨d,a⟩ : D x (.inr u) ∧ route D (.inr u) (.inr t) L := h
    exact ⟨d,ih a⟩

omit [Fintype T] [DecidableEq T] in
lemma reverse {x z : U T} {L : List T} (h : route (flip D) x z L) :
    route D z x L.reverse := by
  induction L generalizing x with
  | nil => exact h
  | cons t L ih =>
    obtain ⟨d,a⟩ : D (.inr t) x ∧ route (flip D) (.inr t) z L := h
    rw [List.reverse_cons]
    exact join (ih a) (show route D (.inr t) x [] from d)

def slack (s : K → K → Prop) :=
  ∀ X Y : Finset K, X.Nonempty → Y ≠ univ →
    (∀ i ∈ X, ∀ j, s i j → j ∈ Y) → X.card + 2 ≤ Y.card

omit [DecidableEq T] in
lemma relabel_slack (s : K → K → Prop) [DecidableRel s] (r c : U T ≃ K)
    (hs : ∀ X : Finset K, X.Nonempty → (univ.filter fun j => ∃ i ∈ X, s i j) ≠ univ →
      X.card + 2 ≤ (univ.filter fun j => ∃ i ∈ X, s i j).card) :
    slack (fun i j => s (r i) (c j)) := by
  intro X Y ne ny h
  let Z := univ.filter fun j => ∃ i ∈ X.image r, s i j
  have sub : Z ⊆ Y.image c := by
    intro j hj
    obtain ⟨_,i,hi,d⟩ := mem_filter.mp hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨l,rfl⟩ := c.surjective j
    exact mem_image.mpr ⟨l,h k hk l d,rfl⟩
  have nz : Z ≠ univ := by
    intro e
    apply ny
    apply eq_univ_iff_forall.mpr
    intro j
    have v := sub (show c j ∈ Z by rw [e]; simp)
    obtain ⟨l,hl,eq⟩ := mem_image.mp v
    exact c.injective eq ▸ hl
  have a := (hs _ (ne.image r) nz).trans (card_le_card sub)
  rwa [card_image_of_injective _ r.injective,card_image_of_injective _ c.injective] at a

lemma many (hs : slack D) (t : T) (dt : D (.inr t) (.inr t)) :
    ∃ i j : F, i ≠ j ∧ (∃ L, route D (.inr t) (.inl i) L) ∧
      ∃ M, route D (.inr t) (.inl j) M := by
  let X := univ.filter fun x : U T => ∃ u : T, x = .inr u ∧ ∃ L, route D (.inr t) x L
  have ne : X.Nonempty := ⟨.inr t,mem_filter.mpr ⟨mem_univ _,t,rfl,[],dt⟩⟩
  have more (i : F) : ∃ j : F, i ≠ j ∧ ∃ L, route D (.inr t) (.inl j) L := by
    by_contra! no
    let Y := insert (Sum.inl i : U T) X
    have ny : Y ≠ univ := by
      intro e
      obtain ⟨j,hj⟩ := exists_ne i
      have : (Sum.inl j : U T) ∈ Y := e.symm ▸ mem_univ _
      simp [Y,X,hj] at this
    have b := hs X Y ne ny (by
      intro x hx y d
      obtain ⟨_,u,rfl,L,hL⟩ := mem_filter.mp hx
      have h := join hL (show route D (.inr u) y [] from d)
      cases y with
      | inl j =>
        have e : i = j := Classical.byContradiction fun n => no j n _ h
        exact mem_insert.mpr (.inl (congrArg Sum.inl e.symm))
      | inr v =>
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,v,rfl,_,h⟩))
    have z : Y.card ≤ X.card + 1 := card_insert_le _ _
    omega
  obtain ⟨i,_,hi⟩ := more 0
  obtain ⟨j,hj,h⟩ := more i
  exact ⟨i,j,hj,hi,h⟩

lemma forbidden (hs : slack D) (ht : slack (flip D)) (t : T) (dt : D (.inr t) (.inr t)) :
    ∃ i j L, ¬inc i j ∧ route D (.inl i) (.inl j) L := by
  obtain ⟨i,k,ik,⟨a,ha⟩,⟨b,hb⟩⟩ := many ht t dt
  obtain ⟨j,l,jl,⟨c,hc⟩,⟨d,hd⟩⟩ := many hs t dt
  by_contra! no
  exact (unique_line i j k l
    (Classical.byContradiction fun n => no _ _ _ n (join (reverse ha) hc))
    (Classical.byContradiction fun n => no _ _ _ n (join (reverse ha) hd))
    (Classical.byContradiction fun n => no _ _ _ n (join (reverse hb) hc))
    (Classical.byContradiction fun n => no _ _ _ n (join (reverse hb) hd))).elim ik jl


section
omit [Fintype T] [DecidableEq T]

lemma split_route {x z : U T} {u : T} (L M : List T) (h : route D x z (L ++ u::M)) :
    route D x (.inr u) L ∧ route D (.inr u) z M := by
  induction L generalizing x with
  | nil => exact h
  | cons v L ih =>
    obtain ⟨a,b⟩ : D x (.inr v) ∧ route D (.inr v) z (L ++ u::M) := h
    exact ⟨⟨a,(ih b).1⟩,(ih b).2⟩

lemma cut_at {x z : U T} {u : T} {L : List T} (h : route D x z L) (hu : u ∈ L) :
    ∃ A B, L = A ++ u::B ∧ route D x (.inr u) A ∧ route D (.inr u) z B := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hu
  exact ⟨A,B,rfl,split_route A B h⟩

lemma prune {x z : U T} {L : List T} (h : route D x z L) :
    ∃ M, route D x z M ∧ M.Nodup ∧ ∀ t ∈ M, t ∈ L := by
  induction L generalizing x with
  | nil => exact ⟨[],h,by simp⟩
  | cons u L ih =>
    obtain ⟨a,b⟩ : D x (.inr u) ∧ route D (.inr u) z L := h
    obtain ⟨M,m,nd,sub⟩ := ih b
    by_cases e : u ∈ M
    · obtain ⟨A,B,rfl,_,s⟩ := cut_at m e
      have n := (List.nodup_append.mp nd).2.1
      exact ⟨u::B,⟨a,s⟩,n,fun t ht => List.mem_cons_of_mem _ (sub t (List.mem_append_right _ ht))⟩
    · exact ⟨u::M,⟨a,m⟩,List.nodup_cons.mpr ⟨e,nd⟩,fun t ht =>
        (List.mem_cons.mp ht).elim (fun e => List.mem_cons.mpr (.inl e))
          (fun m => List.mem_cons_of_mem _ (sub t m))⟩

variable (P : F → F → List T)

def start (i : F) (x : U T) :=
  x = .inl i ∨ ∃ j t, inc i j ∧ t ∈ P i j ∧ x = .inr t

def finish (j : F) (y : U T) :=
  y = .inl j ∨ ∃ i t, inc i j ∧ t ∈ P i j ∧ y = .inr t

def corner (i j a b : F) := inc i b ∧ inc a b ∧ inc a j

lemma has_corner : ∀ i j, ¬inc i j → ∃ a b, inc i b ∧ inc a b ∧ inc a j := by decide

lemma same_corner {i j a b c d : F} (n : ¬inc i j) (p : corner i j a b)
    (q : corner i j c d) (e : inc a d) : a = c ∧ b = d := by
  have ia : i ≠ a := fun eq => n (eq.symm ▸ p.2.2)
  have dj : d ≠ j := fun eq => n (eq ▸ q.1)
  exact ⟨(unique_line a d c j e p.2.2 q.2.1 q.2.2).resolve_right dj,
    (unique_line i b a d p.1 q.1 p.2.1 e).resolve_left ia⟩

def shortcut (D : U T → U T → Prop) (n : ℕ) :=
  ∃ i j x y L, ¬inc i j ∧ start P i x ∧ finish P j y ∧ route D x y L ∧ L.length = n

lemma minimal_transfer (h : ∃ i j L, ¬inc i j ∧ route D (.inl i) (.inl j) L) :
    ∃ i j x y L, ¬inc i j ∧ start P i x ∧ finish P j y ∧ route D x y L ∧
      ∀ a b u v M, start P a u → finish P b v → route D u v M → M.length < L.length → inc a b := by
  obtain ⟨i,j,L,n,d⟩ := h
  have a : ∃ k, shortcut P D k := ⟨_,i,j,_,_,L,n,.inl rfl,.inl rfl,d,rfl⟩
  obtain ⟨i,j,x,y,L,n,s,f,r,e⟩ := Nat.find_spec a
  refine ⟨i,j,x,y,L,n,s,f,r,?_⟩
  intro i' j' u v M m p d lt
  by_contra no
  rw [e] at lt
  exact Nat.find_min a lt ⟨i',j',u,v,M,no,m,p,d,rfl⟩

lemma one_intersection (dis : ∀ a b c d, (a,b) ≠ (c,d) → (P a b).Disjoint (P c d)) {i j : F} {x y : U T} {L : List T}
    (n : ¬inc i j) (s : start P i x) (f : finish P j y) (r : route D x y L)
    (mn : ∀ a b u v M, start P a u → finish P b v → route D u v M → M.length < L.length → inc a b) :
    ∃ a b, corner i j a b ∧ ∀ c d, inc c d → (c,d) ≠ (a,b) → L.Disjoint (P c d) := by
  have cp (a b : F) (inc' : inc a b) (t) (ht : t ∈ L) (onp : t ∈ P a b) : corner i j a b := by
    obtain ⟨A,B,e,pre,post⟩ := cut_at r ht
    refine ⟨mn _ _ _ _ _ s (.inr ⟨a,t,inc',onp,rfl⟩) pre ?_,inc',
      mn _ _ _ _ _ (.inr ⟨b,t,inc',onp,rfl⟩) f post ?_⟩ <;>
      rw [e,List.length_append,List.length_cons] <;> omega
  by_cases hit : ∃ a b t, inc a b ∧ t ∈ L ∧ t ∈ P a b
  · obtain ⟨a,b,t,ab,ht,pt⟩ := hit
    obtain ⟨A,B,eq,pre,post⟩ := cut_at r ht
    have p := cp a b ab t ht pt
    refine ⟨a,b,p,?_⟩
    intro c d cd ne u hu pu
    have q := cp c d cd u hu pu
    rw [eq,List.mem_append,List.mem_cons] at hu
    rcases hu with ha|rfl|hb
    · obtain ⟨J,K,e,_,v⟩ := cut_at pre ha
      have cb := mn c b _ _ _ (.inr ⟨d,_,cd,pu,rfl⟩) (.inr ⟨a,_,ab,pt,rfl⟩) v
        (by simp only [eq,e,List.length_append,List.length_cons]; omega)
      exact ne (Prod.ext (same_corner n q p cb).1 (same_corner n q p cb).2)
    · exact dis c d a b ne pu pt
    · obtain ⟨J,K,e,v,_⟩ := cut_at post hb
      have ad := mn a d _ _ _ (.inr ⟨b,_,ab,pt,rfl⟩) (.inr ⟨c,_,cd,pu,rfl⟩) v
        (by simp only [eq,e,List.length_append,List.length_cons]; omega)
      exact ne (Prod.ext (same_corner n p q ad).1 (same_corner n p q ad).2).symm
  obtain ⟨a,b,c⟩ := has_corner i j n
  exact ⟨a,b,c,fun i j e _ t ht hp => hit ⟨i,j,t,e,ht,hp⟩⟩

end

def rowMap : Fin 12 → F → F
  | 0 => ![0, 1, 2, 6, 5, 3, 4]
  | 1 => ![0, 2, 1, 6, 3, 5, 4]
  | 2 => ![0, 6, 1, 2, 4, 5, 3]
  | 3 => ![0, 1, 3, 4, 5, 2, 6]
  | 4 => ![0, 3, 1, 4, 2, 5, 6]
  | 5 => ![0, 4, 1, 3, 6, 5, 2]
  | 6 => ![0, 2, 4, 5, 3, 6, 1]
  | 7 => ![0, 4, 2, 5, 6, 3, 1]
  | 8 => ![0, 5, 2, 4, 1, 3, 6]
  | 9 => ![0, 3, 5, 6, 2, 1, 4]
  | 10 => ![0, 5, 3, 6, 1, 2, 4]
  | 11 => ![0, 6, 3, 5, 4, 2, 1]

def colMap : Fin 12 → F → F
  | 0 => ![2, 1, 3, 0, 4, 5, 6]
  | 1 => ![2, 3, 1, 0, 5, 4, 6]
  | 2 => ![2, 0, 1, 3, 6, 4, 5]
  | 3 => ![4, 1, 3, 0, 2, 6, 5]
  | 4 => ![4, 3, 1, 0, 6, 2, 5]
  | 5 => ![4, 0, 1, 3, 5, 2, 6]
  | 6 => ![5, 3, 0, 1, 2, 4, 6]
  | 7 => ![5, 0, 3, 1, 4, 2, 6]
  | 8 => ![5, 1, 3, 0, 6, 2, 4]
  | 9 => ![6, 3, 1, 0, 4, 5, 2]
  | 10 => ![6, 1, 3, 0, 5, 4, 2]
  | 11 => ![6, 0, 3, 1, 2, 4, 5]

lemma maps_ok : ∀ k,
    (∀ i j, rowMap k i = rowMap k j → i = j) ∧
    (∀ i j, colMap k i = colMap k j → i = j) ∧
    (∀ i j, board i j → inc (rowMap k i) (colMap k j)) := by decide

lemma map_index : ∀ j a b, ¬inc 0 j → inc 0 b → inc a b → inc a j →
    ∃ k, rowMap k 0 = 0 ∧ colMap k 0 = j ∧ rowMap k 1 = a ∧ colMap k 1 = b := by decide

lemma shift : ∀ i j k, inc (i+k) (j+k) ↔ inc i j := by decide

lemma layout (i j a b : F) (no : ¬inc i j) (p : corner i j a b) :
    ∃ r c : Perm F, r 0 = i ∧ c 0 = j ∧ r 1 = a ∧ c 1 = b ∧
      ∀ x y, board x y → inc (r x) (c y) := by
  have sub (x y : F) : inc (x-i) (y-i) ↔ inc x y := by
    simpa using (shift (x-i) (y-i) i).symm
  have n : ¬inc 0 (j-i) := by simpa using mt (sub i j).mp no
  have e : inc 0 (b-i) := by simpa using (sub i b).mpr p.1
  obtain ⟨k,ri,cj,ra,cb⟩ := map_index _ _ _ n e ((sub a b).mpr p.2.1) ((sub a j).mpr p.2.2)
  obtain ⟨u,v,ok⟩ := maps_ok k
  let r : Perm F := Equiv.ofBijective (rowMap k)
    (Finite.injective_iff_bijective.mp (fun {_ _} => u _ _))
  let c : Perm F := Equiv.ofBijective (colMap k)
    (Finite.injective_iff_bijective.mp (fun {_ _} => v _ _))
  refine ⟨r.trans (Equiv.addRight i),c.trans (Equiv.addRight i),?_,?_,?_,?_,?_⟩
  · change rowMap k 0 + i = i
    rw [ri,zero_add]
  · change colMap k 0 + i = j
    rw [cj,sub_add_cancel]
  · change rowMap k 1 + i = a
    rw [ra,sub_add_cancel]
  · change colMap k 1 + i = b
    rw [cb,sub_add_cancel]
  · exact fun x y h => (shift _ _ i).mpr (ok x y h)


section
omit [Fintype T] [DecidableEq T]

variable (P : F → F → List T)

def model (D : U T → U T → Prop) :=
  (∀ i j, (P i j).Nodup) ∧
  (∀ i j k l, (i,j) ≠ (k,l) → (P i j).Disjoint (P k l)) ∧
  (∀ t, D (.inr t) (.inr t)) ∧
  ∀ i j, inc i j → route D (.inl i) (.inl j) (P i j)

lemma usable (m : model P D)
    (h : ∃ i j L, ¬inc i j ∧ route D (.inl i) (.inl j) L) :
    ∃ i j a b Q, ¬inc i j ∧ corner i j a b ∧ route D (.inl i) (.inl j) Q ∧ Q.Nodup ∧
      ∀ k l, inc k l → k ≠ i → l ≠ j → (k,l) ≠ (a,b) → Q.Disjoint (P k l) := by
  obtain ⟨i,j,x,y,L,no,s,f,r,mn⟩ := minimal_transfer P h
  obtain ⟨a,b,co,avoid⟩ := one_intersection P m.2.1 no s f r mn
  let good (u : T) := ∀ k l, inc k l → k ≠ i → l ≠ j → (k,l) ≠ (a,b) → u ∉ P k l
  have safe (u) (hu : u ∈ L) : good u := fun k l e _ _ n => avoid k l e n hu
  have left : ∃ A, route D (.inl i) y A ∧ ∀ u ∈ A, good u := by
    rcases s with rfl|⟨k,t,e,ht,rfl⟩
    · exact ⟨L,r,safe⟩
    obtain ⟨A,B,eq,p,_⟩ := cut_at (m.2.2.2 i k e) ht
    have ok (u) (hu : u ∈ P i k) : good u := fun c d _ n _ _ =>
      m.2.1 i k c d (fun e => n (congrArg Prod.fst e.symm)) hu
    refine ⟨_,join p r,?_⟩
    intro u hu
    rw [List.mem_append,List.mem_cons] at hu
    rcases hu with ha|rfl|hl
    · exact ok u (by rw [eq]; exact List.mem_append_left _ ha)
    · exact ok _ ht
    · exact safe u hl
  obtain ⟨A,p,ok⟩ := left
  have both : ∃ Q, route D (.inl i) (.inl j) Q ∧ ∀ u ∈ Q, good u := by
    rcases f with rfl|⟨k,t,e,ht,rfl⟩
    · exact ⟨A,p,ok⟩
    obtain ⟨B,C,eq,_,q⟩ := cut_at (m.2.2.2 k j e) ht
    have ok' (u) (hu : u ∈ P k j) : good u := fun c d _ _ n _ =>
      m.2.1 k j c d (fun e => n (congrArg Prod.snd e.symm)) hu
    refine ⟨_,join p q,?_⟩
    intro u hu
    rw [List.mem_append,List.mem_cons] at hu
    rcases hu with ha|rfl|hl
    · exact ok u ha
    · exact ok' _ ht
    · exact ok' u (by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hl))
  obtain ⟨Q,pr,goodQ⟩ := both
  obtain ⟨Q',pr',nd,sub⟩ := prune pr
  exact ⟨i,j,a,b,Q',no,co,pr',nd,
    fun k l e n₁ n₂ n₃ u hu => goodQ u (sub u hu) k l e n₁ n₂ n₃⟩

end

def reorder (r c : Perm F) (D : U T → U T → Prop) (x y : U T) :=
  D ((Equiv.sumCongr r (Equiv.refl T)) x) ((Equiv.sumCongr c (Equiv.refl T)) y)

omit [Fintype T] [DecidableEq T] in
lemma route_reorder (r c : Perm F) (x y : U T) (L : List T) :
    route D ((Equiv.sumCongr r (Equiv.refl T)) x) ((Equiv.sumCongr c (Equiv.refl T)) y) L →
      route (reorder r c D) x y L := by
  induction L generalizing x with
  | nil => exact id
  | cons t L ih =>
    intro h
    have step := ih (.inr t)
    unfold route at h
    rw [List.foldr_cons] at h
    exact ⟨h.1,step h.2⟩

omit [Fintype T] [DecidableEq T] in
lemma trials_fit {P : F → F → List T} (m : model P D) (r c : Perm F) (ok : ∀ i j, board i j → inc (r i) (c j))
    (Q : List T) (nd : Q.Nodup) (rt : route D (.inl (r 0)) (.inl (c 0)) Q)
    (dis : ∀ k l, inc k l → k ≠ r 0 → l ≠ c 0 → (k,l) ≠ (r 1,c 1) → Q.Disjoint (P k l))
    (k : Fin 6) :
    compatible (reorder r c D) (fun i j => if i=0 ∧ j=0 then Q else P (r i) (c j))
      (trial k) := by
  have regular (i) (h : ¬(i=0 ∧ trial k i=0)) : inc (r i) (c (trial k i)) :=
    ok _ _ ((trial_board k i).resolve_left h)
  have safe (zero : trial k 0 = 0) (j) (nj : j ≠ 0) :
      Q.Disjoint (P (r j) (c (trial k j))) := by
    have neq : trial k j ≠ 0 := fun e => nj ((trial k).injective (e.trans zero.symm))
    refine dis _ _ (regular j (fun p => nj p.1)) (fun h => nj (r.injective h)) (fun h => neq (c.injective h)) ?_
    intro e
    have h1 : j = 1 := r.injective (congrArg Prod.fst e)
    have h2 : trial k j = 1 := c.injective (congrArg Prod.snd e)
    exact trial_avoid k zero (h1 ▸ h2)
  constructor
  · intro i
    dsimp only
    split_ifs with h
    · obtain ⟨rfl,z⟩ := h
      refine ⟨nd,route_reorder r c _ _ _ ?_⟩
      rw [z]
      exact rt
    exact ⟨m.1 _ _,route_reorder r c _ _ _ (m.2.2.2 _ _ (regular i h))⟩
  · intro i j ne
    dsimp only
    split_ifs with hi hj hj
    · exact False.elim (ne (hi.1.trans hj.1.symm))
    · exact safe (hi.1 ▸ hi.2) j (fun h => ne (hi.1.trans h.symm))
    · exact (safe (hj.1 ▸ hj.2) i (fun h => ne (h.trans hj.1.symm))).symm
    · exact m.2.1 _ _ _ _ (fun e => ne (r.injective (congrArg Prod.fst e)))

lemma obstruction (P : F → F → List T) (m : model P D)
    (sg : ∀ r c : Perm F, signed (reorder r c D))
    (hs : slack D) (ht : slack (flip D)) (t : T) : False := by
  obtain ⟨i,j,a,b,Q,n,co,rt,nd,dis⟩ := usable P m (forbidden hs ht t (m.2.2.1 t))
  obtain ⟨r,c,ri,cj,ra,cb,ok⟩ := layout i j a b n co
  subst i j a b
  let L := fun i j => if i=0 ∧ j=0 then Q else P (r i) (c j)
  obtain ⟨W,e,eq⟩ := coarse_sign (sg r c) (fun t => m.2.2.1 t) L
  exact impossible W e (fun k => eq _ (trials_fit m r c ok Q nd rt dis k))

end FanoTransfer

open FanoTransfer

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro K _ _ s _ b N _ _ rows cols sg T r c P m count
  have : Finite T := Finite.of_injective (fun t : T => r (.inr t))
    (r.injective.comp Sum.inr_injective)
  let : Fintype T := Fintype.ofFinite T
  let : DecidableEq T := Classical.typeDecidableEq _
  let D : U T → U T → Prop := fun i j => s (r i) (c j)
  have paths (x : U T) (j : F) (L : List T) :
      L.foldr (fun t rest z => s z (c (.inr t)) ∧ rest (r (.inr t)))
        (fun z => s z (c (.inl j))) (r x) → route D x (.inl j) L := by
    induction L generalizing x with
    | nil => exact id
    | cons t L ih =>
      rw [List.foldr_cons]
      exact fun h => ⟨h.1,ih _ h.2⟩
  have hm : model P D := ⟨m.1,m.2.1,m.2.2.1,fun i j e => paths _ _ _ (m.2.2.2 i j e)⟩
  have plus : slack D := relabel_slack s r c rows
  have minus : slack (flip D) := relabel_slack (fun j i => s i j) c r cols
  have sign (u v : Perm F) : signed (reorder u v D) :=
    signed_relabel s ((Equiv.sumCongr u (Equiv.refl T)).trans r)
      ((Equiv.sumCongr v (Equiv.refl T)).trans c) sg
  by_cases ne : Nonempty T
  · exact obstruction P hm sign plus minus (Classical.choice ne)
  have empty (i j : F) : P i j = [] := by
    cases P i j with
    | nil => rfl
    | cons t _ => exact False.elim (ne ⟨t⟩)
  simp [empty] at count
