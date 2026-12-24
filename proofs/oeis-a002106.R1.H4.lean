import OMAReductions.R_oeis_a002106_R1

/-!
# Transitive groups of degree twelve
Credit: @dywsy21

We prove the two bounds independently. For the lower bound we certify
stabilizer chains and compute invariants distinguishing 301 actions.
For the upper bound we partition by least block size. The primitive
case gives six possibilities. For block sizes two, three and four we
lift through elementary abelian layers, obtaining at most 182, 73
and 29 classes respectively. For two blocks of six we study the two
projections of the kernel on blocks and get eleven more possibilities.
-/

namespace Twelve

open Equiv OMA.S_oeis_a002106

abbrev X := Fin 12
abbrev P := Perm X
abbrev GP := Subgroup P

/-! ## Encoding the permutations

The i-th hexadecimal digit, starting at the units, is the image of i.
Only multiplication needs to be implemented faithfully. The candidate
inverse used in sifting is a hint, checked by multiplying back.
-/

def pt (n : ℕ) : X := Fin.ofNat 12 n

@[simp] theorem pt_val (i : X) : pt i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem val_pt {n : ℕ} (h : n < 12) : (pt n).val = n := Nat.mod_eq_of_lt h

def atD (p i : ℕ) : ℕ := (p >>> (4*i)) % 16

def fill : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 16 * fill n (fun i => f (i+1))

def pack (f : ℕ → ℕ) : ℕ :=
  f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 *
    (f 6 + 16 * (f 7 + 16 * (f 8 + 16 * (f 9 + 16 * (f 10 + 16 * f 11))))))))))

theorem fill_eq (f : ℕ → ℕ) : pack f = fill 12 f := by rfl

theorem fill_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    fill n f = fill n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [fill, fill, h 0 (Nat.zero_lt_succ _),
      ih (f := fun j => f (j+1)) (g := fun j => g (j+1))
        (fun j hj => h (j+1) (Nat.succ_lt_succ hj))]

theorem pack_congr {f g : ℕ → ℕ} (h : ∀ i < 12, f i = g i) : pack f = pack g := by
  rw [fill_eq, fill_eq, fill_congr h]

theorem digit_fill {n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 16) (hi : i < n) :
    atD (fill n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have ha := hf 0 (Nat.zero_lt_succ n)
    cases i with
    | zero =>
      simp [fill, atD, Nat.mod_eq_of_lt ha]
    | succ i =>
      have ht := ih (f := fun j => f (j+1)) (i := i)
        (fun j hj => hf _ (Nat.succ_lt_succ hj)) (Nat.lt_of_succ_lt_succ hi)
      rw [fill, atD, Nat.shiftRight_eq_div_pow, show 4 * (i+1) = 4 + 4*i by omega,
        pow_add, ← Nat.div_div_eq_div_mul]
      rw [atD, Nat.shiftRight_eq_div_pow] at ht
      rw [show (f 0 + 16 * fill n (fun j => f (j+1))) / 2^4 =
          fill n (fun j => f (j+1)) by omega]
      exact ht

def enc (p : P) : ℕ := pack (fun i => (p (pt i)).val)

theorem digit {i : ℕ} (p : P) (hi : i < 12) : atD (enc p) i = (p (pt i)).val := by
  rw [enc, fill_eq]
  exact digit_fill (fun j _ => Nat.lt_trans (p (pt j)).isLt (by decide)) hi

@[simp] theorem img (p : P) (x : X) : atD (enc p) x.val = (p x).val := by
  rw [digit p x.isLt, pt_val]

theorem enc_inj : Function.Injective enc := by
  intro p q h
  exact Perm.ext fun i => Fin.ext (by rw [← img p i, ← img q i, h])

def eid : ℕ := 0xba9876543210

@[simp] theorem enc_one : enc 1 = eid := by rfl

def cp (a b : ℕ) : ℕ := pack (fun i => atD a (atD b i))

theorem cp_enc (p q : P) : cp (enc p) (enc q) = enc (p * q) := by
  apply pack_congr
  intro i hi
  rw [digit q hi, img]
  rfl

def pts : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]

theorem mem_pts {i : ℕ} : i ∈ pts ↔ i < 12 := by
  exact (List.mem_range (n := 12) (m := i))

def revCode (p : ℕ) : ℕ := (pts.map fun i => i <<< (4 * atD p i)).sum

def legal (p : ℕ) : Bool :=
  p == pack (atD p) &&
  pts.all (fun i => decide (atD p i < 12) && atD (revCode p) (atD p i) == i)

theorem legal_sound {a : ℕ} (h : legal a) : ∃ p : P, enc p = a := by
  simp only [legal, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    mem_pts] at h
  let f := fun i : X => pt (atD a i.val)
  have hf (i : X) : (f i).val = atD a i.val := val_pt (h.2 i i.isLt).1
  have hi : Function.Injective f := by
    intro i j hij
    have hv := congrArg Fin.val hij
    rw [hf i, hf j] at hv
    exact Fin.ext (by rw [← (h.2 i i.isLt).2, hv, (h.2 j j.isLt).2])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), ?_⟩
  refine Eq.trans ?_ h.1.symm
  apply pack_congr
  intro i hi'
  exact (hf (pt i)).trans (by rw [val_pt hi'])

def span (gs : List ℕ) : GP := Subgroup.closure {p : P | enc p ∈ gs}

theorem gen_mem {gs : List ℕ} {p : P} (h : enc p ∈ gs) : p ∈ span gs :=
  Subgroup.subset_closure h

theorem span_induct {gs : List ℕ} {p : P} (hp : p ∈ span gs) {m : P → Prop}
    (one : m 1) (step : ∀ g : P, enc g ∈ gs → ∀ q, m q → m (g * q)) : m p := by
  change p ∈ (Subgroup.closure {p : P | enc p ∈ gs}).toSubmonoid at hp
  rw [Subgroup.closure_toSubmonoid_of_finite] at hp
  exact Submonoid.closure_induction_left (motive := fun x _ => m x) one
    (fun g hg q _ => step g hg q) hp

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106

/-! ## Stabilizer chain certificates

A row gives a base point, generators, a Schreier tree on the orbit of
the point, and witnesses expressing the next generators as Schreier
generators. The low digit of the tree gives its number of edges.
An edge consists of two digits indexing a generator and an earlier
representative. Lists of representatives are kept in reverse order.
-/

structure Row where
  b : ℕ
  gs : List ℕ
  tree : ℕ
  links : ℕ

abbrev Chain := List Row

def nth (l : List ℕ) (i : ℕ) : ℕ := (l[i]?).getD eid

def grow (gs : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [eid]
  | n+1, k =>
    let rs := grow gs n (k >>> 8)
    cp (nth gs (k % 16)) (nth rs (atD k 1)) :: rs

def Row.reps (r : Row) := grow r.gs (r.tree % 16) (r.tree >>> 4)

def gens : Chain → List ℕ
  | [] => []
  | r::_ => r.gs

def grp (c : Chain) := span (gens c)

def size : Chain → ℕ
  | [] => 1
  | r::t => r.reps.length * size t

def times (x y : ℕ) : ℕ := if y == eid then x else if x == eid then y else cp x y

theorem times_enc (p q : P) : times (enc p) (enc q) = enc (p * q) := by
  unfold times
  split
  · rename_i h
    have h1 : q = 1 := enc_inj ((beq_iff_eq.mp h).trans enc_one.symm)
    simp [h1]
  split
  · rename_i h
    have h1 : p = 1 := enc_inj ((beq_iff_eq.mp h).trans enc_one.symm)
    simp [h1]
  exact cp_enc p q

def words : Chain → List ℕ
  | [] => [eid]
  | r::t => r.reps.flatMap fun a => (words t).map (times a)

def pickRep (r : Row) (p : ℕ) : ℕ :=
  (r.reps.find? (fun a => atD a r.b == atD p r.b)).getD eid

def sift : Chain → ℕ → Bool
  | [], p => p == eid
  | r::t, p =>
    let x := pickRep r p
    let y := cp (revCode x) p
    x == p || (times x y == p && sift t y)

/-- The three digits at a link specify the equality u h = g v. -/
def descend (r : Row) : List ℕ → ℕ → Bool
  | [], _ => true
  | h::hs, k =>
    cp (nth r.reps (k % 16)) h ==
      cp (nth r.gs (atD k 1)) (nth r.reps (atD k 2)) &&
    descend r hs (k >>> 12)

def valid : Chain → Bool
  | [] => true
  | r::t =>
    decide (r.b < 12) &&
    r.gs.all legal &&
    decide ((r.reps.map (fun p => atD p r.b)).Nodup) &&
    (gens t).all (fun h => atD h r.b == r.b) &&
    descend r (gens t) r.links &&
    r.gs.all (fun g => r.reps.all (fun u => sift (r::t) (cp g u))) &&
    valid t

def Known (H : GP) (a : ℕ) := ∃ p ∈ H, enc p = a

theorem known_id (H : GP) : Known H eid := ⟨1, H.one_mem, enc_one⟩

theorem known_cp {H : GP} {a b : ℕ} (ha : Known H a) (hb : Known H b) :
    Known H (cp a b) := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  exact ⟨p*q, H.mul_mem hp hq, (cp_enc p q).symm⟩

theorem known_nth {H : GP} {l : List ℕ} (hl : ∀ a ∈ l, Known H a) (i : ℕ) :
    Known H (nth l i) := by
  unfold nth
  cases h : l[i]? with
  | none => exact known_id H
  | some a => exact hl a (List.mem_of_getElem? h)

theorem known_grow {gs : List ℕ} (hg : gs.all legal) (n k : ℕ) :
    eid ∈ grow gs n k ∧ ∀ a ∈ grow gs n k, Known (span gs) a := by
  have hg' : ∀ g ∈ gs, Known (span gs) g := by
    intro g h
    obtain ⟨p,rfl⟩ := legal_sound (List.all_eq_true.mp hg g h)
    exact ⟨p, gen_mem h, rfl⟩
  induction n generalizing k with
  | zero =>
    simp only [grow, List.mem_singleton]
    exact ⟨trivial, fun _ h => h.symm ▸ known_id _⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (k >>> 8)
    rw [grow]
    refine ⟨List.mem_cons_of_mem _ h₁, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with he | h
    · exact he.symm ▸ known_cp (known_nth hg' (k % 16)) (known_nth h₂ (atD k 1))
    · exact h₂ a h

theorem id_rep (r : Row) : eid ∈ r.reps := by
  suffices ∀ n k, eid ∈ grow r.gs n k from this _ _
  intro n k
  induction n generalizing k with
  | zero => simp [grow]
  | succ n ih => exact List.mem_cons_of_mem _ (ih _)

theorem rep_mem (r : Row) (p : ℕ) : pickRep r p ∈ r.reps := by
  unfold pickRep
  cases h : r.reps.find? _ with
  | none => exact id_rep r
  | some x => exact List.mem_of_find?_eq_some h

theorem id_word (c : Chain) : eid ∈ words c := by
  induction c with
  | nil => simp [words]
  | cons r t ih =>
    exact List.mem_flatMap.mpr ⟨eid, id_rep r, List.mem_map.mpr ⟨eid,ih,by simp [times]⟩⟩

theorem sift_sound {c : Chain} {p : ℕ} (h : sift c p) : p ∈ words c := by
  induction c generalizing p with
  | nil => simpa [sift, words] using h
  | cons r t ih =>
    rw [words]
    apply List.mem_flatMap.mpr
    refine ⟨_,rep_mem r p,List.mem_map.mpr ?_⟩
    simp only [sift, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h₁,h₂⟩
    · exact ⟨eid,id_word t, by simpa [times] using h⟩
    · exact ⟨_,ih h₂,h₁⟩

theorem descend_sound {r : Row} {gs : List ℕ} {k : ℕ}
    (hg : r.gs.all legal) (h : descend r gs k) : span gs ≤ span r.gs := by
  refine (Subgroup.closure_le (span r.gs)).mpr ?_
  intro p hp
  change enc p ∈ gs at hp
  have hr : ∀ a ∈ r.reps, Known (span r.gs) a := (known_grow hg _ _).2
  have hg' : ∀ a ∈ r.gs, Known (span r.gs) a := by
    intro a ha
    obtain ⟨q,rfl⟩ := legal_sound (List.all_eq_true.mp hg _ ha)
    exact ⟨q,gen_mem ha,rfl⟩
  induction gs generalizing k with
  | nil => simp at hp
  | cons a as ih =>
    simp only [descend, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hp with he | he
    · subst a
      obtain ⟨u,hu,eu⟩ := known_nth hr (k % 16)
      obtain ⟨v,hv,ev⟩ := known_cp (known_nth hg' (atD k 1)) (known_nth hr (atD k 2))
      have ep := h.1
      rw [← eu, cp_enc, ← ev] at ep
      have hmul : u * p ∈ span r.gs := (enc_inj ep).symm ▸ hv
      simpa using (span r.gs).mul_mem ((span r.gs).inv_mem hu) hmul
    · exact ih h.2 he

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106

/-- The expansion is a duplicate-free enumeration of exactly the group.
For the largest groups the expansion only occurs in the correctness proof. -/
structure Sound (c : Chain) : Prop where
  subset : ∀ a ∈ words c, Known (grp c) a
  complete : ∀ p ∈ grp c, enc p ∈ words c
  unique : (words c).Nodup

theorem length_words (c : Chain) : (words c).length = size c := by
  induction c with
  | nil => rfl
  | cons r t ih =>
    rw [words, size]
    generalize r.reps = rs
    induction rs with
    | nil => simp
    | cons a rs j =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, j,
        List.length_cons, Nat.succ_mul, add_comm]

theorem Sound.card {c : Chain} (v : Sound c) : Nat.card (grp c) = size c := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← length_words,
    ← List.toFinset_card_of_nodup v.unique]
  refine Finset.card_bij (fun (x : grp c) _ => enc x.1) ?_ ?_ ?_
  · exact fun x _ => List.mem_toFinset.mpr (v.complete _ x.2)
  · exact fun x _ y _ h => Subtype.ext (enc_inj h)
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := v.subset _ (List.mem_toFinset.mp hb)
    exact ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩

structure Step (r : Row) (t : Chain) : Prop where
  bound : r.b < 12
  reps : ∀ a ∈ r.reps, Known (span r.gs) a
  diff : (r.reps.map (fun p => atD p r.b)).Nodup
  fixes : ∀ p ∈ grp t, p (pt r.b) = pt r.b
  sub : grp t ≤ span r.gs
  shifts : ∀ g ∈ r.gs, ∀ u ∈ r.reps, cp g u ∈ words (r::t)

theorem step_of_valid {r : Row} {t : Chain} (h : valid (r::t)) :
    Step r t ∧ valid t := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hg⟩,hd⟩,hf⟩,hs⟩,hc⟩,ht⟩ := h
  refine ⟨⟨hb,(known_grow hg _ _).2,hd,?_,descend_sound hg hs,?_⟩,ht⟩
  · intro p hp
    refine span_induct (gs := gens t) (m := fun g => g (pt r.b) = pt r.b) hp rfl ?_
    intro g h q hq
    rw [Perm.mul_apply, hq]
    have ha := beq_iff_eq.mp (List.all_eq_true.mp hf _ h)
    rw [digit _ hb] at ha
    exact Fin.ext (ha.trans (val_pt hb).symm)
  · intro g h u hu
    exact sift_sound (List.all_eq_true.mp (List.all_eq_true.mp hc g h) u hu)

namespace Step

variable {r : Row} {t : Chain}

theorem split_word (h : Step r t) (v : Sound t) {a : ℕ} (ha : a ∈ words (r::t)) :
    ∃ u : P, enc u ∈ r.reps ∧ ∃ q ∈ grp t, enc (u*q) = a := by
  rw [words] at ha
  obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
  obtain ⟨u,_,rfl⟩ := h.reps _ hx
  obtain ⟨q,hq,rfl⟩ := v.subset _ hy
  exact ⟨u,hx,q,hq,(times_enc u q).symm⟩

theorem insert_word (v : Sound t) {u q : P} (hu : enc u ∈ r.reps) (hq : q ∈ grp t) :
    enc (u*q) ∈ words (r::t) := by
  rw [words]
  exact List.mem_flatMap.mpr ⟨_,hu,List.mem_map.mpr ⟨_, v.complete _ hq, times_enc u q⟩⟩

theorem word_mul (h : Step r t) (v : Sound t) {p q : P} (hp : enc p ∈ words (r::t))
    (hq : q ∈ grp t) : enc (p*q) ∈ words (r::t) := by
  obtain ⟨u,hu,z,hz,he⟩ := h.split_word v hp
  rw [← enc_inj he, mul_assoc]
  exact insert_word v hu ((grp t).mul_mem hz hq)

theorem same_image (h : Step r t) {x y : P} {s z : P} (hs : s ∈ grp t) (hz : z ∈ grp t)
    (he : times (enc x) (enc s) = times (enc y) (enc z)) :
    atD (enc x) r.b = atD (enc y) r.b := by
  rw [times_enc, times_enc] at he
  have a := DFunLike.congr_fun (enc_inj he) (pt r.b)
  rw [Perm.mul_apply, Perm.mul_apply, h.fixes s hs, h.fixes z hz] at a
  rw [digit x h.bound, digit y h.bound, a]

theorem nodup (h : Step r t) (v : Sound t) : (words (r::t)).Nodup := by
  rw [words, List.nodup_flatMap]
  constructor
  · intro a ha
    obtain ⟨p,_,rfl⟩ := h.reps a ha
    apply v.unique.map_on
    intro x hx y hy e
    obtain ⟨u,_,rfl⟩ := v.subset _ hx
    obtain ⟨q,_,rfl⟩ := v.subset _ hy
    rw [times_enc, times_enc] at e
    exact congrArg enc (mul_left_cancel (enc_inj e))
  · have hn := List.pairwise_map.mp h.diff
    apply hn.imp_of_mem
    intro x y hx hy ne a ax ay
    obtain ⟨u,_,rfl⟩ := h.reps x hx
    obtain ⟨q,_,rfl⟩ := h.reps y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ax
    obtain ⟨j,hj,he⟩ := List.mem_map.mp ay
    obtain ⟨s,hs,rfl⟩ := v.subset _ hi
    obtain ⟨z,hz,rfl⟩ := v.subset _ hj
    exact ne (h.same_image hs hz he.symm)

theorem sound (h : Step r t) (v : Sound t) : Sound (r::t) := by
  refine ⟨?_,?_,h.nodup v⟩
  · intro a ha
    obtain ⟨u,hu,q,hq,he⟩ := h.split_word v ha
    obtain ⟨w,hw,ew⟩ := h.reps _ hu
    have hu' := (enc_inj ew) ▸ hw
    exact ⟨u*q,(span r.gs).mul_mem hu' (h.sub hq),he⟩
  · intro p hp
    refine span_induct (gs := r.gs) (m := fun x => enc x ∈ words (r::t)) hp (by rw [enc_one]; exact id_word _) ?_
    intro g hg x hx
    obtain ⟨u,hu,s,hs,he⟩ := h.split_word v hx
    have ht := h.shifts _ hg _ hu
    rw [cp_enc] at ht
    rw [← enc_inj he, ← mul_assoc]
    exact h.word_mul v ht hs

theorem stabilizer (h : Step r t) (v : Sound t) {p : P} :
    p ∈ grp t ↔ p ∈ grp (r::t) ∧ p (pt r.b) = pt r.b := by
  constructor
  · exact fun hp => ⟨h.sub hp,h.fixes p hp⟩
  rintro ⟨hp,hf⟩
  obtain ⟨u,hu,q,hq,he⟩ := h.split_word v ((h.sound v).complete _ hp)
  have eqp := enc_inj he
  rw [← eqp, Perm.mul_apply, h.fixes q hq] at hf
  have ei : enc 1 ∈ r.reps := enc_one.symm ▸ id_rep r
  have ee : atD (enc u) r.b = atD (enc 1) r.b := by rw [digit u h.bound, hf, digit 1 h.bound]; rfl
  have eu := enc_inj (List.inj_on_of_nodup_map h.diff hu ei ee)
  rwa [← eqp, eu, one_mul]

end Step

theorem valid_sound {c : Chain} (h : valid c) : Sound c := by
  induction c with
  | nil =>
    refine ⟨?_,?_,by simp [words]⟩
    · intro a ha
      have : a = eid := by simpa [words] using ha
      rw [this]
      exact known_id _
    · intro p hp
      refine span_induct (gs := gens []) (m := fun x => enc x ∈ words []) hp (by simp [words]) ?_
      intro g hg
      simp [gens] at hg
  | cons r t ih =>
    obtain ⟨s,v⟩ := step_of_valid h
    exact s.sound (ih v)

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106

/-! ## Invariants of a group with a marked point -/

theorem sum_pts (f : ℕ → ℕ) : (pts.map f).sum = ∑ i : X, f i.val := by
  rw [← List.sum_toFinset f (show pts.Nodup by decide)]
  symm
  refine Finset.sum_bij (fun (x : X) _ => x.val) ?_ ?_ ?_ ?_
  · exact fun x _ => List.mem_toFinset.mpr (mem_pts.mpr x.isLt)
  · exact fun _ _ _ _ => Fin.ext
  · intro b hb
    exact ⟨⟨b,mem_pts.mp (List.mem_toFinset.mp hb)⟩,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem sum_initial (f : ℕ → ℕ) (j : X) :
    ((List.range j.val).map f).sum = ∑ i ∈ Finset.Iio j, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range]
  symm
  refine Finset.sum_bij (fun (x : X) _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr (List.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hx)))
  · exact fun _ _ _ _ => Fin.ext
  · intro b hb
    have h := List.mem_range.mp (List.mem_toFinset.mp hb)
    exact ⟨⟨b,lt_trans h j.isLt⟩,Finset.mem_Iio.mpr h,rfl⟩
  · exact fun _ _ => rfl

def inversions (a : ℕ) : ℕ :=
  (pts.map fun j => ((List.range j).map fun i => if atD a i < atD a j then 0 else 1).sum).sum

theorem sign_formula (p : P) : p.sign = (-1 : ℤˣ) ^ inversions (enc p) := by
  rw [Perm.sign_eq_prod_prod_Iio, inversions, sum_pts, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [sum_initial _ j, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [img, ← Fin.lt_def]
  split <;> simp

def evenGroup (gs : List ℕ) : Bool := gs.all (fun a => inversions a % 2 == 0)

theorem evenGroup_iff {gs : List ℕ} (hl : gs.all legal) :
    evenGroup gs = true ↔ span gs ≤ alternatingGroup X := by
  have parity (p : P) : p ∈ alternatingGroup X ↔ inversions (enc p) % 2 = 0 := by
    rw [Perm.mem_alternatingGroup, sign_formula, neg_one_pow_eq_one_iff_even (by decide),
      Nat.even_iff]
  rw [evenGroup, List.all_eq_true, span, Subgroup.closure_le]
  constructor
  · intro h p hp
    exact (parity p).mpr (beq_iff_eq.mp (h _ hp))
  · intro h a ha
    obtain ⟨p,rfl⟩ := legal_sound (List.all_eq_true.mp hl _ ha)
    exact beq_iff_eq.mpr ((parity p).mp (h ha))

def fixedCount (a : ℕ) : ℕ := (pts.map fun i => if atD a i == i then 1 else 0).sum

def returnTime (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    let j := atD a i
    if j == 0 then 1 else 1 + returnTime a n j

def weight (k a : ℕ) : ℕ :=
  let d := returnTime a 12 0 + 2
  if k % 2 == 0 then d*d else
    let v := 1 + 7 * fixedCount a + 2 * fixedCount (cp a a)
    d*d * (v*v)

theorem conj_pt (u p : P) (x : X) : (MulAut.conj u p) (u x) = u (p x) := by
  simp [MulAut.conj_apply, Perm.mul_apply]

theorem fixed_conj (u p : P) :
    fixedCount (enc (MulAut.conj u p)) = fixedCount (enc p) := by
  rw [fixedCount, fixedCount, sum_pts, sum_pts]
  symm
  apply Fintype.sum_equiv u
  intro i
  simp only [img, conj_pt, beq_iff_eq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]

theorem return_conj (u p : P) (h0 : u 0 = 0) (n : ℕ) (x : X) :
    returnTime (enc (MulAut.conj u p)) n (u x).val = returnTime (enc p) n x.val := by
  induction n generalizing x with
  | zero => simp only [returnTime]
  | succ n ih =>
    have h : (u (p x)).val = 0 ↔ (p x).val = 0 := by
      change (u (p x)).val = (0 : X).val ↔ (p x).val = (0 : X).val
      rw [Fin.val_inj, Fin.val_inj, ← u.injective.eq_iff (a := p x) (b := 0), h0]
    simp only [returnTime, img, conj_pt, beq_iff_eq, h, ih]

theorem weight_conj (u : P) (h0 : u 0 = 0) (k : ℕ) (p : P) :
    weight k (enc (MulAut.conj u p)) = weight k (enc p) := by
  have h := return_conj u p h0 12 0
  rw [h0] at h
  simp only [Fin.val_zero] at h
  rw [weight, weight, h, fixed_conj, cp_enc, cp_enc, ← map_mul, fixed_conj]

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106
open scoped Classical

/-- The point stabilizer as a subgroup of the ambient symmetric group. -/
def baseGroup (G : GP) : GP := G ⊓ MulAction.stabilizer P (0 : X)

theorem mem_base {G : GP} {p : P} : p ∈ baseGroup G ↔ p ∈ G ∧ p 0 = 0 := Iff.rfl

abbrev orb (S : GP) (x : X) := {y : X // ∃ p ∈ S, p x = y}

noncomputable def width (G : GP) (x : X) := Nat.card (orb (baseGroup G) x)

/-- The weighted size of the transporter from zero to x. -/
noncomputable def mass (G : GP) (k : ℕ) (x : X) : ℕ :=
  ∑ g : G, if g.val 0 = x then weight k (enc g.val) else 0

def combine (k n m : ℕ) : ℕ :=
  if k == 0 then 16 ^ n else if k.testBit n then m*m else 0

noncomputable def area (G : GP) (k : ℕ) (x : X) : ℕ := combine k (width G x) (mass G k x)

noncomputable def total (G : GP) (k : ℕ) := ∑ x : X, area G k x

/-- At k = 0 this uses just the subdegrees. Other k select which subdegrees to
inspect further. The low bit selects the weight. -/
noncomputable def baseKey (G : GP) : ℕ := by
  classical
  exact 2^55 * Nat.card G + 2 * total G 0 + if G ≤ alternatingGroup X then 0 else 1

structure Carries (u : P) (G H : GP) : Prop where
  zero : u 0 = 0
  mem : ∀ p : P, p ∈ G ↔ MulAut.conj u p ∈ H

namespace Carries

variable {u : P} {G H : GP}

theorem self {p : P} (h : p ∈ baseGroup G) : Carries p G G := by
  obtain ⟨hp,h0⟩ := mem_base.mp h
  refine ⟨h0,fun q => ?_⟩
  rw [MulAut.conj_apply]
  constructor
  · exact fun hq => G.mul_mem (G.mul_mem hp hq) (G.inv_mem hp)
  · intro hq
    simpa [mul_assoc] using G.mul_mem (G.inv_mem hp) (G.mul_mem hq hp)

theorem base (h : Carries u G H) : Carries u (baseGroup G) (baseGroup H) := by
  refine ⟨h.zero,fun p => ?_⟩
  rw [mem_base, mem_base, h.mem p]
  have ht := conj_pt u p 0
  rw [h.zero] at ht
  rw [ht]
  exact and_congr_right fun _ => (u.injective.eq_iff (a := p 0) (b := 0)).symm.trans
    (by rw [h.zero])

theorem moves (h : Carries u G H) (x y : X) :
    (∃ p ∈ G, p x = y) ↔ ∃ q ∈ H, q (u x) = u y := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,(h.mem p).mp hp,conj_pt u p x⟩
  · rintro ⟨q,hq,eq⟩
    obtain ⟨p,rfl⟩ := (MulAut.conj u).surjective q
    rw [conj_pt] at eq
    exact ⟨p,(h.mem p).mpr hq,u.injective eq⟩

theorem width_eq (h : Carries u G H) (x : X) : width G x = width H (u x) :=
  Nat.card_congr (u.subtypeEquiv (p := fun y => ∃ p ∈ baseGroup G, p x = y)
    (q := fun y => ∃ p ∈ baseGroup H, p (u x) = y) (h.base.moves x))

def equiv (h : Carries u G H) : G ≃ H :=
  (MulAut.conj u).toEquiv.subtypeEquiv (p := fun p => p ∈ G) (q := fun p => p ∈ H) h.mem

theorem mass_eq (h : Carries u G H) (k : ℕ) (x : X) : mass G k x = mass H k (u x) := by
  unfold mass
  apply Fintype.sum_equiv h.equiv
  intro p
  have he : (h.equiv p).val = MulAut.conj u p.val := rfl
  have hz := conj_pt u p.val 0
  rw [h.zero] at hz
  simp only [he, hz, u.injective.eq_iff, weight_conj u h.zero]

theorem area_eq (h : Carries u G H) (k : ℕ) (x : X) : area G k x = area H k (u x) := by
  rw [area, area, h.width_eq, h.mass_eq]

theorem total_eq (h : Carries u G H) (k : ℕ) : total G k = total H k :=
  Fintype.sum_equiv u _ _ (h.area_eq k)

theorem even_iff (h : Carries u G H) : G ≤ alternatingGroup X ↔ H ≤ alternatingGroup X := by
  have e (p : P) : MulAut.conj u p ∈ alternatingGroup X ↔ p ∈ alternatingGroup X := by
    rw [Perm.mem_alternatingGroup, Perm.mem_alternatingGroup, MulAut.conj_apply,
      map_mul, map_mul, map_inv, mul_comm (Perm.sign u), mul_inv_cancel_right]
  constructor
  · intro hg q hq
    obtain ⟨p,rfl⟩ := (MulAut.conj u).surjective q
    exact (e p).mpr (hg ((h.mem _).mpr hq))
  · exact fun hh p hp => (e p).mp (hh ((h.mem _).mp hp))

theorem key_eq (h : Carries u G H) : baseKey G = baseKey H := by
  classical
  simp only [baseKey, Nat.card_congr h.equiv, h.total_eq, h.even_iff]

end Carries

/-- Transitivity lets us arrange for a conjugator to fix the marked point. -/
theorem mark {a b : T 12} (h : conjRel 12 a b) : ∃ u, Carries u a.1 b.1 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨k,hk,he⟩ := b.2 (v 0) 0
  refine ⟨k*v,he,fun p => ?_⟩
  have h₁ : p ∈ a.1 ↔ MulAut.conj v p ∈ b.1 := by
    rw [← hv]
    exact (Subgroup.mem_map_iff_mem (f := (MulAut.conj v).toMonoidHom) (MulAut.conj v).injective).symm
  rw [map_mul, MulAut.mul_apply, h₁, MulAut.conj_apply k]
  constructor
  · exact fun hp => b.1.mul_mem (b.1.mul_mem hk hp) (b.1.inv_mem hk)
  · intro hp
    simpa [mul_assoc] using b.1.mul_mem (b.1.inv_mem hk) (b.1.mul_mem hp hk)

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106

/-! ## Computing with suborbits

Each cell supplies one representative, via a transversal index, and
a tree for the orbit of that representative under the point stabilizer.
Closure on generators proves that this tree covers the entire suborbit.
-/

def subTree (t : Chain) (c : ℕ) := grow (gens t) (atD c 1) (c >>> 8)

def mover (r : Row) (c : ℕ) := nth r.reps (c % 16)

def region (r : Row) (t : Chain) (c : ℕ) : List ℕ :=
  (subTree t c).map (fun a => atD a (atD (mover r c) 0))

def closedOn (gs ys : List ℕ) : Bool :=
  gs.all (fun g => ys.all (fun y => ys.contains (atD g y)))

def covers (r : Row) (t : Chain) (cs : List ℕ) : Bool :=
  let ys := cs.flatMap (region r t)
  decide ys.Nodup && pts.all (fun i => ys.contains i) &&
    cs.all (fun c => closedOn (gens t) (region r t c))

def readMass (r : Row) (t : Chain) (k c : ℕ) :=
  ((words t).map fun a => weight k (times (mover r c) a)).sum

def subtotal (r : Row) (t : Chain) (k c : ℕ) :=
  let n := (region r t c).length
  n * combine k n (readMass r t k c)

def evaluate (r : Row) (t : Chain) (cs : List ℕ) (k : ℕ) :=
  (cs.map (subtotal r t k)).sum

theorem gens_ok {t : Chain} (ht : valid t) : (gens t).all legal := by
  cases t with
  | nil => rfl
  | cons r t =>
    simp only [valid, Bool.and_eq_true] at ht
    exact ht.1.1.1.1.1.2

theorem closed_mem {t : Chain} {ys : List ℕ} (h : closedOn (gens t) ys)
    {x : X} (hx : x.val ∈ ys) {p : P} (hp : p ∈ grp t) : (p x).val ∈ ys := by
  simp only [closedOn, List.all_eq_true, List.contains_iff_mem] at h
  refine span_induct (gs := gens t) (m := fun g => (g x).val ∈ ys) hp hx ?_
  intro g hg q hq
  simpa only [img,Perm.mul_apply] using h (enc g) hg (q x).val hq

structure Model (r : Row) (t : Chain) : Prop where
  step : Step r t
  zero : r.b = 0
  tailOK : valid t

namespace Model

variable {r : Row} {t : Chain}

theorem stab (m : Model r t) : grp t = baseGroup (grp (r::t)) := by
  ext p
  rw [m.step.stabilizer (valid_sound m.tailOK), mem_base, m.zero]
  rfl

theorem root (m : Model r t) (c : ℕ) : Known (grp (r::t)) (mover r c) :=
  known_nth m.step.reps _

theorem reaches (m : Model r t) (c : ℕ) {u : P} (hu : enc u = mover r c) {a : ℕ}
    (ha : a ∈ region r t c) : ∃ p ∈ grp t, (p (u 0)).val = a := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,hp,rfl⟩ := (known_grow (gens_ok m.tailOK) _ _).2 g hg
  refine ⟨p,hp,?_⟩
  rw [← hu, show atD (enc u) 0 = (u 0).val from img u 0, img]

theorem in_range (m : Model r t) (c : ℕ) {a : ℕ} (ha : a ∈ region r t c) : a < 12 := by
  obtain ⟨u,_,hu⟩ := m.root c
  obtain ⟨p,_,rfl⟩ := m.reaches c hu ha
  exact (p (u 0)).isLt

theorem root_mem (m : Model r t) (c : ℕ) {u : P} (hu : enc u = mover r c) : (u 0).val ∈ region r t c := by
  have h : enc 1 ∈ subTree t c := enc_one.symm ▸ (known_grow (gens_ok m.tailOK) _ _).1
  apply List.mem_map.mpr
  refine ⟨_, h, ?_⟩
  rw [← hu, show atD (enc u) 0 = (u 0).val from img u 0, img]
  rfl

theorem width_at (m : Model r t) (c : ℕ) {u : P} (hu : enc u = mover r c)
    (hn : (region r t c).Nodup) (hc : closedOn (gens t) (region r t c)) :
    width (grp (r::t)) (u 0) = (region r t c).length := by
  classical
  unfold width
  rw [← m.stab]
  let : Fintype (orb (grp t) (u 0)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← List.toFinset_card_of_nodup hn]
  refine Finset.card_bij (fun (y : orb (grp t) (u 0)) _ => y.val.val) ?_ ?_ ?_
  · rintro ⟨y,p,hp,rfl⟩ _
    exact List.mem_toFinset.mpr (closed_mem hc (m.root_mem c hu) hp)
  · exact fun _ _ _ _ h => Subtype.ext (Fin.ext h)
  · intro a ha
    obtain ⟨p,hp,h⟩ := m.reaches c hu (List.mem_toFinset.mp ha)
    exact ⟨⟨p (u 0),p,hp,rfl⟩,Finset.mem_univ _,h⟩

theorem mass_at (m : Model r t) (c k : ℕ) {u : P} (hu : u ∈ grp (r::t)) (he : enc u = mover r c) :
    mass (grp (r::t)) k (u 0) = readMass r t k c := by
  classical
  have v := valid_sound m.tailOK
  unfold mass readMass
  rw [← Finset.sum_filter, ← List.sum_toFinset _ v.unique, ← he]
  refine Finset.sum_bij (fun (x : grp (r::t)) _ => enc (u⁻¹ * x.val)) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    apply List.mem_toFinset.mpr
    apply v.complete
    rw [m.stab, mem_base]
    exact ⟨(grp (r::t)).mul_mem ((grp (r::t)).inv_mem hu) x.2,by simp [Perm.mul_apply,hx']⟩
  · intro x _ y _ h
    exact Subtype.ext (mul_left_cancel (enc_inj h))
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := v.subset _ (List.mem_toFinset.mp ha)
    rw [m.stab, mem_base] at hp
    refine ⟨⟨u*p,(grp (r::t)).mul_mem hu hp.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · exact (Perm.mul_apply u p 0).trans (congrArg u hp.2)
    · change enc (u⁻¹ * (u*p)) = enc p
      rw [inv_mul_cancel_left]
  · intro x _
    rw [times_enc, mul_inv_cancel_left]

theorem sum_cell (m : Model r t) (c k : ℕ) (hn : (region r t c).Nodup)
    (hc : closedOn (gens t) (region r t c)) :
    ((region r t c).map fun i => area (grp (r::t)) k (pt i)).sum = subtotal r t k c := by
  obtain ⟨u,hg,hu⟩ := m.root c
  have eq : ∀ a ∈ region r t c, area (grp (r::t)) k (pt a) = area (grp (r::t)) k (u 0) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := m.reaches c hu ha
    rw [pt_val]
    rw [m.stab] at hp
    exact ((Carries.self hp).area_eq k (u 0)).symm
  rw [List.map_congr_left eq, List.map_const', List.sum_replicate_nat,
    area, m.width_at c hu hn hc, m.mass_at c k hg hu]
  rfl

theorem transitive (m : Model r t) {cs : List ℕ} (hc : covers r t cs) : TransitiveSubgroup 12 (grp (r::t)) := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  have reach (x : X) : ∃ g ∈ grp (r::t), g 0 = x := by
    obtain ⟨c,_,hx⟩ := List.mem_flatMap.mp (hc.1.2 x.val (mem_pts.mpr x.isLt))
    obtain ⟨u,hu,he⟩ := m.root c
    obtain ⟨p,hp,ep⟩ := m.reaches c he hx
    exact ⟨p*u,(grp (r::t)).mul_mem (m.step.sub hp) hu,Fin.ext ep⟩
  intro x y
  obtain ⟨p,hp,rfl⟩ := reach x
  obtain ⟨q,hq,rfl⟩ := reach y
  exact ⟨q*p⁻¹,(grp (r::t)).mul_mem hq ((grp (r::t)).inv_mem hp),by simp⟩

theorem total_eq (m : Model r t) {cs : List ℕ} (hc : covers r t cs) (k : ℕ) :
    total (grp (r::t)) k = evaluate r t cs k := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
  have he : (cs.flatMap (region r t)).toFinset = pts.toFinset := by
    ext i
    simp only [List.mem_toFinset]
    refine ⟨fun hi => ?_,hc.1.2 i⟩
    obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hi
    exact mem_pts.mpr (m.in_range c hm)
  let f := fun i => area (grp (r::t)) k (pt i)
  have hall := sum_pts f
  simp only [f,pt_val] at hall
  rw [total, ← hall, ← List.sum_toFinset _ (show pts.Nodup by decide), ← he,
    List.sum_toFinset _ hc.1.1]
  have aux := hc.1.1
  clear he
  have hcs := hc.2
  clear hc
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.nodup_append] at aux
    rw [List.flatMap_cons,List.map_append,List.sum_append,m.sum_cell c k aux.1
        (hcs c (by simp)),ih aux.2.1 (fun d hd => hcs d (List.mem_cons_of_mem _ hd))]
    rfl

end Model

end Twelve

namespace Twelve

open Equiv OMA.S_oeis_a002106

/-- A key states the result of two invariant tests. Entries with the same
first result use the same test parameter k for the second result. -/
structure Key where
  a : ℕ
  k : ℕ
  b : ℕ

def Key.real (l : Key) : Prop := ∃ A : T 12, baseKey A.val = l.a ∧ total A.val l.k = l.b

def Key.before (l r : Key) : Prop :=
  l.a < r.a ∨ (l.a = r.a ∧ l.k = r.k ∧ l.b < r.b)

instance (l r : Key) : Decidable (l.before r) := by unfold Key.before; infer_instance

theorem Key.trans {u v w : Key} (h : u.before v) (g : v.before w) : u.before w := by
  unfold Key.before at *
  omega

def sorted : List Key → Bool
  | [] => true
  | [_] => true
  | a::b::l => decide (a.before b) && sorted (b::l)

theorem sorted_sound {l : List Key} (h : sorted l) : l.Pairwise Key.before := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact List.pairwise_singleton _ _
    | cons b l =>
      simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,hw⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | he
      · exact h.1
      · exact Key.trans h.1 ((List.pairwise_cons.mp hw).1 c he)

structure Entry where
  key : Key
  top : Row
  tail : Chain
  cells : List ℕ

def Entry.chain (w : Entry) : Chain := w.top :: w.tail

def Entry.accept (w : Entry) : Bool :=
  valid w.chain &&
  w.top.b == 0 &&
  covers w.top w.tail w.cells &&
  w.key.a == (2^55 * size w.chain + 2 * evaluate w.top w.tail w.cells 0 +
    if evenGroup w.top.gs then 0 else 1) &&
  w.key.b == evaluate w.top w.tail w.cells w.key.k

theorem Entry.correct {w : Entry} (h : w.accept) :
    TransitiveSubgroup 12 (grp w.chain) ∧ baseKey (grp w.chain) = w.key.a ∧
    total (grp w.chain) w.key.k = w.key.b := by
  classical
  simp only [Entry.accept, Entry.chain, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hv,h0⟩,hc⟩,ha⟩,hb⟩ := h
  have hs := step_of_valid hv
  have m : Model w.top w.tail := ⟨hs.1,h0,hs.2⟩
  refine ⟨m.transitive hc, ?_,(m.total_eq hc w.key.k).trans hb.symm⟩
  have he : evenGroup w.top.gs = true ↔ grp (w.top::w.tail) ≤ alternatingGroup X :=
    evenGroup_iff (gens_ok hv)
  by_cases ev : grp (w.top::w.tail) ≤ alternatingGroup X <;>
    simp only [baseKey,Entry.chain,(valid_sound hv).card,m.total_eq hc,ha,he,ev,if_true,if_false]

theorem Key.lower {l : List Key} (hs : l.Pairwise Key.before) (hv : ∀ k ∈ l, k.real) :
    l.length ≤ OMA.S_oeis_a002106.a 12 := by
  classical
  let f (i : Fin l.length) := Classical.choose (hv (l.get i) (List.get_mem _ _))
  let q := fun i => Quotient.mk (conjSetoid 12) (f i)
  have hn : ∀ i j : Fin l.length, i < j → q i ≠ q j := by
    intro i j hij eq
    have h := (List.pairwise_iff_get.mp hs) i j hij
    have hi : baseKey (f i).1 = (l.get i).a ∧ total (f i).1 (l.get i).k = (l.get i).b :=
      Classical.choose_spec (hv (l.get i) (List.get_mem _ _))
    have hj : baseKey (f j).1 = (l.get j).a ∧ total (f j).1 (l.get j).k = (l.get j).b :=
      Classical.choose_spec (hv (l.get j) (List.get_mem _ _))
    obtain ⟨u,hu⟩ := mark (@Quotient.exact _ (conjSetoid 12) (f i) (f j) eq)
    have eq₁ := hi.1.symm.trans (hu.key_eq.trans hj.1)
    rcases h with h | ⟨_,hk,hl⟩
    · exact h.ne eq₁
    · have h₂ := hi.2
      rw [hu.total_eq,hk,hj.2] at h₂
      exact hl.ne h₂.symm
  have hq : Function.Injective q := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (hn i j h e).elim
    · exact h
    · exact (hn j i h e.symm).elim
  simpa only [Fintype.card_fin,OMA.S_oeis_a002106.a] using Fintype.card_le_of_injective q hq

theorem table_bound {L : List Entry} (h : L.all Entry.accept) (hs : sorted (L.map Entry.key)) :
    L.length ≤ a 12 := by
  rw [← List.length_map (f := Entry.key)]
  apply Key.lower (sorted_sound hs)
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  obtain ⟨ht,he⟩ := Entry.correct (List.all_eq_true.mp h w hw)
  exact ⟨⟨_,ht⟩,he⟩

end Twelve

namespace Twelve

/-! ## The certificates
Group numbers in comments refer to the numbering of the degree twelve
catalogue of GAP TransGrp, data/trans12.grp, based on Gordon Royle,
The transitive groups of degree twelve, J. Symbolic Comput. 4 (1987).
The ordering below is by invariant key. No classification result or
external calculation is assumed in the verification. -/


/-- For compactness generator tables are indexed by ten bits. The
dictionary, row data and keys are input to the same verifier. -/
def dic (i : ℕ) : ℕ :=
  let d := if i < 128 then 0xb56879a43120b9a435687120b9a8712435600a978653421bb9a8756431205168732a9b40573b498a6210ba1836547290b29476583a103a587694b21090b21654387ab87432165a9023487659ab01ba9214365870b436587a9210250781a34b69b21a98765430b83a52749610b2587a143690b61872943a5072983a54b6107a183694b2503698b2547a102a9567834b01b4321659a780b21345678a902456903b7a8193285a7641b0b789a5621430356129a0b784b129a56873400a978564312bb9a78653412029a658734b01b213465879a0b879a6512430ab9126453780189a567234b0ab9786453120b3421569a8700a987653412bba9785634210b6534a978120b65349a87120ba9215634870b437856a92102a97834560b1b789a4356120b9a786543210543876ba9210b9a8765431200a987653421bba9875643120ba9786534210b9a875643210ab9423186750527496b81a3079a0b5643128b12439a875609ab816345270546b902718a336947a18b25027056389ab4181ab092745633218ba9476507a14b2583690b25436987a10ba0576813249b168792435a02798a3546b106439a0b1287532547698ba1010ba9876543289ab05634127ba94321876503a90b6587214543a90b21876b2187a943650b6543a9872101a90b876543294312870b56ab129a43785601b0489756a23a837b6429150ab305172946839a85271b6405762a9b10843519246b738a02a0573846b192795a6813b402a6b738405198195a6273b40b21436587a90521430b87a96b21a965874305a9870b43216ba9216543870b438765a9210b498165a32705a9276b43810b102798a35462138a9b465703a18b69472503a58b6147290b0123456789a123456789ab0ba76983254010814a9b7653261485b7923a0b432165a9870213540879ba6879ba6213540b6183a5072947294b6183a505a3270b49816549216ba3870b492705a381623456789ab015a3816b49270210ba9876543294b6183a5072705a3816b49543210ba98763210ba98765490b21436587a09a78563412ba9b4657021383546b102798a
    else if i < 256 then 0x8465a3b7921071a43968b520ab98231467507a54b298361014365a9870b2278a934650b1b564378a9120b4365a987210b78a95643120783ab61294508a9b76243510b21a96587340b6543879a210b654378a9210b87a95643120b342165a9780943650b2187ab435678a9210b653487a9120ba9216534870b432165a9780b438756a9210b4378659a210b432765a98102345687a90b1b12436587a90b21346587a90b21435687a90b9a876534210b6543a987120b5643a987210b6534a9872100a987654321bba9876543120ba9876534210ba9875643210ba9786543210b9a8765432103102b98a75465b68172493a09b2857a4136025b8a1746930ba1876943250b2987a5436103a98b6547210b6453a897201a294b3156780ba3816549270b492765a38105a3876b492102a9873516b40ba3216549870b795a38462108a6b495732101879a3465b02b561278349a090b65872143ab65a92143870b4365a921870b43a987652109ba857641320b942718a35066934a17825b0523496781ab01a78963452b052b81a7496307214b6583a907694ba183250b436587a9120b879a3465210b87a95621430b341265a9870b342156a9780b789a6521430b431256a978050b21a987436b56439a87120b87a94365210265349a870b1b4356a978120156439a870b2b43659a87120b438756a9120b78a96521340b3478569a2101436587a90b2159a267b3480507294b6183a789456123ab0b78a96534120b9a874356120b879a5643120b431265a9870b4321569a870b432156a9870ba9874365120b87a95643210b789a56432100a987564321b10b438765a92ba9875634120b9a785643210b21346578a90a0b214365789b21435678a90b9a78563421009a87436521bb9a874365120b87a96534120b789a564312050b2187a9436b78a94365120b78a95643210b198a65732402a9b76843510b798a65132402a9576843b1020ba98765431a0b214365879ba9875634210ba97856432100a987654312bba9876534120ba97865431206758ab94231063942b58a71023186754ab90143a987650b2
    else if i < 384 then 0x7698ba543210178a90b65432b128765439a0ba9872134650b65879a43210ba9436587210b6587a94321023546798ab10293861b4a5702174a9b86530b6534a9782106210ba3879545198a6243b702a6873b495105798462a3b105a6b73849210879546ba32107894b6123a501490725a36b85816ba329470529a3874b6107ab23458961034b67a9852101a98765430b2b21876543a90ba9658743210b87a96543210ba86420975319a7531b8642083a965b24710b412305a78965a7896b4123056341ab892707168b92435a07254b6983a102305a7896b41b56479a8312036547a98b2106947a503218bba5836947210b6947a5832107a58b6943210b3759486a2013756a894b012ab37864591207564b9a831207291b3456a80246ba3579810643210ba9875b1278a943650b65439a87210b6543a978210643a90b21875b12435687a90b56439a87210b65439a78210b21876534a90b9a436587210ba9435687210b6578a9432105a1836b47290b29a765834103ab876945210187650ba9432b6578a943120b127856439a0b65431278a90b9a436578210b5687a934210b65789a43210ba9276543810ba3876549210b498765a32105a9876b43210621430b87a95b219a6587430021436587a9bba9270543816ba3276549810549876ba3210169a7850b43203456789a12bb4365a1278907a1852b6943056ba923874107692ba345810ba1492705836076589a1432b961a3452b870b89a567214303256b47a9810b458329a7610583a74b692101a987650b4320789a563412bb43a98721650ba9438765210b65a987432100ab987654321ab0532817649a12754b3986069538ab421702567a348b910b9a4312875601ba897645320ab5423986710a39427186b506b54a3982710b52871a4396063982b54a71056749ab81230214ba9876503547290ba1836ba58761432902345a7816b09503294ba1876b6143a587290b69872543a107654ba9832106927450381ab521a36b8749038b476925a10b568721439a076843510ba92b198465732a0b162738a9540b462a38795105468a3279b10
    else if i < 512 then 0x7294b6153a80ba6579843210ba98435762108a9b46573210b468795a3210ba9876513240ba95768432108a9576b43210ba6879543210b798a65432108a9b765432109ab856741230b69a725438109a783654b2105a387694b210b49a785632107ab8569432102a98765430b1b218765439a0b786543a9210b78659a43210b78a96543210ba9567843210b56879a43210b789a65432102a9873546b10b738a6549210ba38465792108a9b735462108a6b79543210b768a9543210879ba6543210b1a4392875602718a3546b902398a7546b102354a7986b10a9076583214b34ba985672109856b47a321096ba52741830b4967a523810967a3254b810563a7294b8109876345ab2105836749ab21074ba58963210b12a98765340b783465a9210b569a8743210b87569a4321023186750ab94ab34261897502738a6549b102a9843576b10ba6873549210879ba3546210b798465a3210876ba9543210074532b819a697301b2a486572a394516b80ba79854621308b34a267591052b8a3964710a3694875b2107596b8a342101a98b67452309ab816543270b89472563a105ab8367492105a7896b43210b498732a6510b738a6249510849b735a621056349ab81270b012345a789656789ab4123056741ab89230b6187a543290b198a6543270b198765a32402a9876b43510ba9276843510ba3879546210b498a65732105a9b76843210ba1876543290ba9836547210ba9476583210ba5876943210b6987a5432107a98b65432105a3416b892702758a3946b106794ab582310a0b658721439b659a2143870b43a97865210b56349a78210b439a78652103789a204b615219ba65438707534b6a89120b9a5318072647561b9483a207594b3a86120b438a9576210ba6270843519b195762a3840b495a6273810ba6573249810b768435a9210b465798a3210549ba68732105768a9b432102745a3896b0156781ab492305a7416b89230b452709a3816ba98361472509ab8123456705a3896b412707a94b6583210543290ba1876294b6187a503ba1476583290ba5476983210b6983a547210
    else if i < 640 then 0xba98765432010ba9876543212ba987654310ba9876453210ba9867543210ba8976543210ab9876543210ba98765430211ba9876543202ba987654130b2a98765431032ba98765410ab9876534210ab9876453210ab9875643210ab9867543210ab9786543210ab89765432109ba8765432101a98765432b01ab896745230b29876543a10ba9856743210ba9678543210ba7896543210b89a765432109ab87654321029a78563410b129876543ab092b876543a1094ba78563210b89a567432107a96b85432109ab6785432109a78b654321098ba765432101a987654b230ba1896745230b29a78563410b49a785236103ab8967452105a389674b210ba9478563210b69a785432107ab8965432105198b467032aa754169b0238746a2859b130729463b158a0486b9327a510795a243b86107b346a5982107493a86b5210a75b8469321059864a7b3210ba0576843219 else 0
  (d >>> (48*(i%128))) % 281474976710656

def readGens : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,c => dic (c%1024) :: readGens n (c>>>10)

def readRow (a : ℕ) : Row × ℕ :=
  let n := atD a 1
  let c := a >>> (8+10*n)
  let w := 4+8*(c%16)
  let u := c >>> w
  let v := 12*(u%16)
  (⟨a%16,readGens n (a>>>8),c % (2^w),(u>>>4) % (2^v)⟩,u >>> (4+v))

def readRows : ℕ → ℕ → Chain
  | 0,_ => []
  | n+1,a => (readRow a).1 :: readRows n (readRow a).2

def readCells : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,a =>
    let w := 8+8*(atD a 1)
    a % (2^w) :: readCells n (a>>>w)

def entry (a : ℕ) : Entry :=
  let c := a >>> 244
  let r := readRow (c>>>4)
  ⟨⟨a%(2^84),(a>>>84)%4096,(a>>>96)%(2^48)⟩,r.1,readRows (c%16) r.2,
   readCells ((a>>>144)%16) (a>>>148)⟩

def b1 := [
  0x11102120313131303020b000012000209060a010705080004030bc0000000016d9002000000600000000000180,
  0x448880c50901490908cac0200c04300080903070206010a0504000bc000000002c33002000000600000000000180,
  0x448884c8c8c8c8c8c88ac040140630000050a04030902080701060bc000000006833002000000600000000000180,
  0x11102120312121212121b01c04200060401080905000a0703020bc000000004493002000000600000000000181,
  0x11102121203131212111b0100820003040506070800090a01020bc000000028893002000000600000000000181,
  0x10244404040048408880c4848488888ac0a0240430101080200160a00140000190b9000000003f60004000000c00000000000cc1,
  0x10244404040044888880c8c8c8c8c84ac0402c08301050409001008001a0100120b9000000043560004000000c00000000000cc1,
  0x103044410400448884c8c50905054946c0a0100d301040a0013001901001200180b8000000005150004000000c00000000001080,
  0x40e1101010012232032434332434323b0140603c0440109001108001a04001200160b800000000a322004000000c00000000001080,
  0x10404400c400448880c8c108c508c10ac110000130105001a00120800001300140b800000000f788004000000c00000000001080,
  0x104844004484084c884c8c884c84ac0201012301090200001a0016001500110b8000000012710004000000c00000000001080,
  0x1038440404004840888888888888884ac0803c0430103001706001a09001200110b8000000000840000000000c00000000001081,
  0x4131101210011111021212121203131b05015201020015001600170019001a0b7000000006988004000000c00000000001441,
  0x105844080400448880c508c10504c4c6c1701804301050012001a0011001400160b700000000f082004000000c00000000001441,
  0x105844080400448880c508c10504c4c6c1702004301050010001a0019001400130b7000000031282004000000c00000000001441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v1 : b1.all Entry.accept := by decide +kernel

def b2 := [
  0x2060448084044840884084c8c0c4c886c050181830100050902000027010000260b80000000049cb00200000120000000000c0c0,
  0x2064440044840884084c884c8c88ac050181930101030905000027000000280b80000000157cb00200000120000000000c0c0,
  0x8181100100111021212121201111b020182010600080100002a040000230b800000001116000800000120000000000c0c1,
  0x8191100100111021212121111111b020192010600080100002a040000230b800000010c56000800000120000000000c0c1,
  0x206844c444044840888880c8c888884ac0406c1a30106090000250000230000240b6000000009030000000001200000000012060,
  0x10704800441d070844040008044844888480404444448ac0a0101c30207030016011a02001501190b8000000029810004000001800000000001080,
  0x10784c04040041e07c84808400448884c8c508c508c88ac0201020302080a0601190114001300100b800000005ef10004000001800000000001080,
  0x10704800441d0708440440448448884c8c0c8c0c88ac070101c30200050012011a07001401110b8000000029810004000001800000000001081,
  0x10704804440040c07484004050800448884c8c8c8c8c8c88ac040200d302070a0110001809011200130b8000000277310004000001800000000001081,
  0x111130240e2101003020011222220323232323212b03c0402c08401090018011a0011001111320b6000000040620000000001800000000080c41,
  0x308444044400448880c8c108c880c84ac020880430108090400000032000000300b6000c77e36560013000001800000000100080,
  0x1111308c122132600020113102133213333213313b008230101240109020000111135001111310b6000c8e83c960013000001800000000100080].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v2 : b2.all Entry.accept := by decide +kernel

def b3 := [
  0xc241111210011102121203131303131b010252010a080500000030000000370b6000ccb81f910013000001800000000100080,
  0x4444c0c09884048004800448884c8c8c8c8c8c88ac04034273010a090700111131001111360b600103660f910013000001800000000100080,
  0x111130a0102100901720011223330425350627343b0a4110000140103080700111134001111320b6001036658018013000001800000000100080,
  0x4444c130a884084400448884c8c104c8848446c2b05015301080014001111390011113a0b5000000026d48010000001800000000100441,
  0xc2c1100310011101021212031313021b0b40120100000031060019000000340b5000000032a08010000001800000000100441,
  0x102e1190910011102110101010111110b0bc3020103000000004a00000000420b4000000a00020000000001e00000001400040,
  0x10c44c008400448230c884054000800448880c50908c509088ac020cc3430208011a01150011260011210b600000002d60000800000240000000000c840,
  0x431130101010020d4312110200920011102120203120313041b0d837202030018001401002a0100270b600000005370000800000240000000000c840,
  0x4381200210011208c192101080820112232233332033122313b0140603c1940208011a00002501100011270b600000007980000800000240000000000c840,
  0x10c44c008400448230c8840a4040800448884c8c508c508c88ac390d0023020a011901170011220011240b600000004458000800000240000000000c841,
  0x10e0480084004482306484041c1c8044848484088888888480ac0803c1930207011a00002901130011220b600000043158000800000240000000000c841].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v3 : b3.all Entry.accept := by decide +kernel

def b4 := [
  0x10e8480444004481a0ec84410848800448880c8c8c8c8c8c88ac040f008302040801002a0001200011250b6000000009030000000002400000000012061,
  0x10f4480084004483e0fc844a0088804484084c8c10501458902c401043f302011700002900002100112a0b5000000044100008000002400000000012420,
  0x43d120101000021083f2111940220100111021203121212111b10c3f202011100112a0000220000280b500000015d080008000002400000000012420,
  0x444084814440648404000080800444084c8c1090908cac021101930103020105000011102120540b700000005d06004000000240000000c0000c1,
  0x44408445409064840580008044840444084808488808ac0b0201930105000902030011102111540b70000001df46004000000240000000c0000c1,
  0x14451160b10011102120202021211010b1183720101001800140000000000570b500000005d06004000000240000000c000841,
  0x4440848144706484054404804484084848084c8c0c446c170201930107011301110011102120560b50000001df46004000000240000000c000841,
  0x1110211150381a2103031120112102222203232222212b03c0406c1a40101190000250011102111540b400000600321000000000240000000c006420,
  0x4440848144806884c8e06080048408880c48484848486c1706804301011a0000210011102120550b400000600321000000000240000000c006421,
  0x4491501010011244a23010000202112c49128c4405818808c00448884c8c50905054946c030104c3030a011600120111001702100b7000000066700004000003000000000001440,
  0x1124540404004491288c0800408004491284d3140420280830011111111111111111111b0dc4c2030a001001120214011600180b700000013c300004000003000000000001440].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v4 : b4.all Entry.accept := by decide +kernel

def b5 := [
  0x11384c04040044e070880840008044090741c3101010160630112232233324342425352b0280402c1c4030a001301190211001201180b70000000bb240004000003000000000001441,
  0x11384c04040044e0708808400080441d0241c3120202060630112232321333333333320b0100b0181c40309001302180116001101170b70000004b1240004000003000000000001441,
  0x41e130101001100307c232120202220011232133314331433323b0082301020402080a0600110033001100300b60000000d97d0012000003000000000100080,
  0x41c12001121230981d070c4040000808c044848484840404848484ac0409c1c3020a030200121235011212380b6000000104cc0012000003000000000100080,
  0x1070480040404c24070840848a08044844888884c8c8c1050ac040941c3020a080500111132010101370b60000001254c0012000003000000000100080,
  0x41c12010100110030740e2101413120011222132323232323222b03c040200d402070a0900010032001100330b6000000080040000000003000000000100081,
  0x44f170101000000313c502311320120011102121212020311100b1440420206001111350000003300190b500129b085200005000003000000000100440,
  0x452130010001314c5221010b1b20000001110211100001110b1483720202001500110031010001300b5001562034200005000003000000000100440,
  0x113c5c4404004400c541548c442c6c800484084c8c1050501488ac0a1540430202001100350011003300190b500003d9f5200005000003000000000100441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v5 : b5.all Entry.accept := by decide +kernel

def b6 := [
  0x41c12001000130581c2103040420112232222333142423132b05c040181c40205011100111133010001370b50001b9d59200005000003000000000100441,
  0x11584c0404000400c56048850104448004848448884c8c888484ac04048573020a011000110038000100320b500101f00d200005000003000000000100441,
  0x45613010100010031585821415b1b20000111110101021201011b1600420201001400110030000100360b50012f3e50200005000003000000000100441,
  0x444440404445c59038848898988004440848480c4c4c0c4c6c0f010253010a080500111110101111770b5000451f82000101000003000001000000080,
  0x448884c8c889c5a16c0e3113123243430011222132323232323222b03c04034274010a090700112221323222760b5000563c42000101000003000001000000080,
  0x11102120203171705d2131211020011102120212020202010b1780420101050600111021202031790b500069ce48000101000003000001000000080,
  0x444444444445c2117c84490808800448884c8c4c4c4c48446c22010603010a080600111111111111700b50007ec0c8000101000003000001000000080,
  0x1c6111b1a10000010000111110010000b1880420101001700000000000000780b4000800000220000000003000001000000440,
  0x444440404445c1218c8404ecac8004444448884c8c8c4c8c6c63010603010a001000111110101111740b4000000062000100000003000001000000441,
  0x11111021203171902a2131430120011102120313031304110b1941420105001800111110212031790b40000000e31c8100000003000001000000441,
  0x1110211021117198672141400120011102120101010211110b1a00420103011600111021102111790b40000000f2000100000003000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v6 : b6.all Entry.accept := by decide +kernel

def b7 := [
  0x21a4480484000086a0fc8401c4048044840888080c508c0c50ac050183f30201040011270000220000280b60001ef3c8100009000003600000000012060,
  0x21a448044400448180fc85c0c0008044840888080c508c1054ac050283f302040000002100002200112a0b6000296894100009000003600000000012060,
  0x86b120121000021b03f2140800020100111021212121111111b0203f202000100002a0011240000230b6000000122760008000003600000000012061,
  0x86b120111001121b43f2150600020100111021203121211111b01c3f20201000000270000260011240b60000009f7b60008000003600000000012061,
  0x46e1201210000111041b86f2150731420100001110212020310001b1c06f20200001100004100001110490b4000000167240020000003c00000001400040,
  0x4711301010011101041c86f2181820220100001110101010211000b1cc6f202020011101045001110104a0b40000003633a0020000003c00000001400040,
  0x10c44c0484000044410311d084848004800448880c50908c109088ac021d43030208000011104a00001110450b4000000412940020000003c00000001400040,
  0x11d84c0404004761dc88008080800448771e0193121201000030213102310223322333323b014061e01940309021500002702100011280b600000000642000000000480000000000c840,
  0x4761301010011d877220020202001121dc78064c4848040000c080048408888888848484ac081e01930308021100002a02140011230b600000000642000000000480000000000c841,
  0x21e44cc484000004c261e884c1004080044888880c8c8c8c8c84ac0406c2730200002600000131000001370b4000000083010000000004800000000106020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v7 : b7.all Entry.accept := by decide +kernel

def b8 := [
  0x4311301410011222132508c321ecc409c040000c00448884c8c508c508c88ac330d07c3020a021902170011222132520b50000000e118004000000480000000c000841,
  0x431130111001212101051f47e1fcc589a0a68a8c00444444444444448884cac7f0dc023020a011701160012121010580b500000017418004000000480000000c000841,
  0x431130211001110212050c47f0c8c4054082c2cc0400484084c8c10504c4c6c7f2003230203021202110011102120580b500000061818004000000480000000c000841,
  0x10e0480084004488888940908c193102401080830112232233222022121013b02c0803c1940208011a01120011222222530b500000077d18004000000480000000c000841,
  0x110844008400448884894812088332616919b1b30000111010102120101021b20c4320201150011222122580200290b400000600321000000000480000000c006420,
  0x10e848084400448884c941a0ec0e3110421203030011222032323232323222b03c040f008402001802012a0011222132550b400000600321000000000480000000c006421,
  0x113c5c00444913c940800008044491284f3303002101030011248413c8541616719606a1b40012232233324342425352b00c04130864040a011601120311001700100b70000002ec900004000006000000000001440,
  0x113c5c00448713c9404000080848821c4f3303002001030012208713c4d4120240460680940011111111111111111111b0dc862040a001001120214031600180b7000000643900004000006000000000001440].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v8 : b8.all Entry.accept := by decide +kernel

def b9 := [
  0x113c5c04040044f21c9404000080844a13c873302001000030312144a13c874111630401271a40011102120313130304140b2240420405011900110012021003160b70000002ec900004000006000000000001441,
  0x113c5c00448713c9404000080848821c4f3303002001030012208713c4d4120240460680940011111111111111111111b228862040a001101130215031700190b70000027c7900004000006000000000001441,
  0x4444c1c22c880400008084c4cc1d2301c22d04040000c4cc0d0080800444488888888888ac040708b30205040300111137021313320b6000000080040000000006000000000100080,
  0xc8d12001010132388d2120210101000011102121212111b0108d20202040600000037010101300b6000000080040000000006000000000100081,
  0xc8f17001000132408f2360b01020000111021202010211010b23c9120200000000350100013101130b5006b60eb9000003000006000000000100440,
  0x111132484f270200102001200324c4f250cd4950128acc004444448884c8c4c4c4c6c95244863020a011212350012003400110b500862d6a1900003000006000000000100440,
  0x44915010100112496230122102001110325c5d2121a91620011102120202121202000b2603720306011000111031001110340b500897fea1000003000006000000000100440,
  0x44915001112849230210002010001326423124c408c494000c00448884c8c508c508c486c030dc4c3030a001001121233010001370b5008d1ff99000003000006000000000100440].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v9 : b9.all Entry.accept := by decide +kernel

def b10 := [
  0x44e1301010011381c22022101201121030240e070c4080101818c04488c8c84cccccccccc82c0f0100b0181c50309021600111131011210370b500034177c800005000006000000000100441,
  0x12685404040049a1588c0444004848c122109b31026000a1b30012232233324343425353b2700415c9d4030a001100121237001212360b500407c034800005000006000000000100441,
  0x4444c9e27c9c0800008040004c9e2809f33717010b1b30000010000010000110000b27c0420201001212320100013001130b50047af16c800005000006000000000100441,
  0x49a15010100126856232230122001122319c84284c50490128a8c004444448884c8c8884446ca10109d3030a001000120038001122320b5004bcf940800005000006000000000100441,
  0x49a150101001268562301111020000003288a32100411120000111110102120202011b28c0420301011500110030000000370b5005a60058800005000006000000000100441,
  0xca41700011113294a623212b1b20000111110101021203100b2980420204000011360011113800110b50079d76f0800005000006000000000100441,
  0x10704800448408880c4c5c590381c3113123222830112112222213232304142b03c040941c4020a080501121022203131770b50015af88a080101000006000001000000080,
  0x1070480044840888084c9c5b0381c3103213320230112121212101012121212b03c0409c1c4020a030201121022202132780b5001a731da080101000006000001000000080].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v10 : b10.all Entry.accept := by decide +kernel

def b11 := [
  0x48b12001001111111101729c8b2131200020112231212101012121223b2a0040348b402030a0201001111111101710b5001fc39c9880101000006000001000000080,
  0x10704801440044408480c485c242a484808494800448880c4c50905050482c07010253020a070400111021203121760b5000800000040000000006000001000000081,
  0x11484c040400040004000401c5208c86cac48c80000004440884800004442c522a83730202011500010001000100700b40034078ae880101000006000001000000440,
  0x12ac4c04c400444440404445cac2b484880c8c80044408480c84844408482cad2a80430203001400111110101111750b4003b62a3a080101000006000001000000440,
  0x113c5c054404004444444445cae13c8dc8c404800448884c8c4c4c4c484cacaf010863020a010011111111117701160b4006951dde880101000006000001000000440,
  0x113c5c004004444444405cb013c8c490404800448884c8c4c4c4c484cacb1010863020a010011111111017701180b4000dba8f4880101000006000001000000441,
  0x113c5c084400484488808081cb213cb33303130323730011222132313143413221b2ccb4010864020a001211222020207700100b4000e2ec8e880101000006000001000000441,
  0x11584c080400444488484041c5608c123140463911130012121122213232221212b08c04048574020a021000111122121010720b40011adaef620101000006000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v11 : b11.all Entry.accept := by decide +kernel

def b12 := [
  0x4561301010012112221203272d4562d8c404c0028a8c004444448884c8c8c4c8c6cb6010573020a011000121122212032740b40015b162d620101000006000001000000441,
  0x4561302610012112221323272dc5618cc48440028a8c004444448884c8c8c4c8c6c63010573020a001000121122213232740b40016114e2220101000006000001000000441,
  0x4561302610012112221323272e0562e4c40440028a8c004444448884c8c8c4c8c6cb9010573020a001000121122213232740b4001a875c0220101000006000001000000441,
  0x44f1701010012112222221272e84f2eccc4510128a8c004444448884c8c8c4c8c6cbb010863020a001211222222127800100b4001a9b2d6880101000006000001000000441,
  0x10c44c000048310e088008488800448bc2f43f31212010b0b30112232233332033302233b0140603c3f403011a0000250011220011270b5000000009210000000006c00000000012420,
  0x431130000120c438220021222001122f0bd0fcc5c14042c2cc044848484088888888480ac0803c3f303011a0000290011230011220b5000000009210000000006c00000000012421,
  0x21ac48440400440004014be0248605c484804484040848080c50884cac0b0203f30200020101240011000100530b5000000345360040000006c0000000c006061,
  0x86b121101001122203252fc090fcc4444040808c0800444084c8c8c50908c2c0a0243f302050200002100112220325a0b50000010d9760040000006c0000000c006061].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v12 : b12.all Entry.accept := by decide +kernel

def b13 := [
  0x21a448054400444084814c00fc8486000080448408480c4c0c509054ac170203f30201120011260011102120550b4000000345360040000006c0000000c006421,
  0x21a448054400444084814c00fc840184048044840408480c4c105494ac170183f30201140011270011102120580b40000010d9760040000006c0000000c006421,
  0x10f44805c40044408480c484860c10fc85c5840480800448880c50904c4888acc230c3f30201110011102120312121870b3009000000210000000006c00012000000420,
  0x33104c4484000044450c53188541584c800448880c8c880c840884ac0231c3030208000011114a00001111460b4000000a00020000000007800000001400040,
  0x47113011100111021202031303193206f2141180820100111011102110212011b3246f20208001110212020313031960b30a0000000020000000007800140000000041,
  0x4ca14000012328cb2301002020112003330cd32cc6062466c6cc00484084c8c8c8c8c8c48ac0432c1b30300122701120032011200340b4000000083010000000009000000000106021,
  0x4ce130101001338cf2200102020011111111533c19340c4808040000c080400448884c8c884c84ac02064d030300021602110011111111550b500000600042000000000900000000c000840,
  0x4761301010011d87722002020200112323235024771e0194102611101000040213101210222022232023b02c081e01940309021202130011232323540b500000600042000000000900000000c000841,
  0x8791340210011111021210071e80e2101013120011222220323232323212b03c0406c2740201012600111110212100770b3000800003010000000009000001000006020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v13 : b13.all Entry.accept := by decide +kernel

def b14 := [
  0x8791311410011102111001173447a2130401020011223320323232323212b3480406c2740200112600111021110011770b3000800003010000000009000001000006021,
  0x8d313001012350d322010000202022354d434cc4c0c808000c0448480000448884c8c88ac05018d330300010000280101230202240b600000000903000000000a200000000012060,
  0x234c4c004048d434c88080000804048d4354d33120240400030100111021212121111111b020d3203000100002a0202240101230b600000000903000000000a200000000012061,
  0x21a448048400444040444040020d60688484a8a080800444084848484c884cac1b0683f30200020011101011101000860b4002ecb58629020100000a200012000000060,
  0x86b1201810011101010211000835cd821412a1b20011000100111110101100b3640620200020011101010211000840b402f37cf8949020100000a200012000000060,
  0x1368640404004da36c9c0400008084dc368db350300100003021370dd368db430300200100004041378dc374da36d44404809819c1d000448884c8c50905054946c03010df3050a011600120311021704100b7000000bb240000400000c000000000001441,
  0x4da19001136cda270100002021370db368d4080040000c0c4dd370db3690c0c00800400010104de374dc36cda5120240460680840011111111111111111111b0dcdf2050a001001120214031604180b7000004b1240000400000c000000000001441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v14 : b14.all Entry.accept := by decide +kernel

def b15 := [
  0x113c5c00448713c9404000080848821c4f331210200003010001321c2313cc4494c0c800448884c8c508c508c486c030dc863040a021001000133010001370b5000000cc390001000000c000000000100440,
  0x113c5c00444913c940800008044492204f33121020010300010032204f048c5012020444c004848448884c8c888484ac04048863040a021000121138000100320b5000000f7880001000000c000000000100440,
  0x113c5c00444913c9408404480044b2104d3101112011030002003380e1388cd088480c8cc0044408480c80044408482ce22a80430403000100340002003000150b500af30a3e90001500000c000000000100441,
  0x44f1700111244f25010000202138c4913ccc044084440c000000ce4394e63101281500130011102120202020001110b2243720406021000010032000000330b500b05614690001500000c000000000100441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v15 : b15.all Entry.accept := by decide +kernel

def b16 := [
  0x113c5c04440044921c9408004080044921c8431001022121300111132105f0c4cc4a8015454c0048408880c880c509014ace70c40430405000100360011113201190b500b21b83e90001500000c000000000100441,
  0x44e13010100110033a08b22020202201020133a08c22cc4040404c0cc044848484840404848484ac0402c8b3030a021200120036010201310b501808ee1b20001500000c000000000100441,
  0x44e13010100110033a08d22013101201011233a08e234c4040404c0cc044848484840404848484ac0402c8d3030a021300120036010112300b501b778b6b20001500000c000000000100441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v16 : b16.all Entry.accept := by decide +kernel

def b17 := [
  0x1268544404004400ce93a88c4804048044804ceb3b0ea3100141421230000001110210000001110b3a83720302001500110031011201300b501cb0625b20001500000c000000000100441,
  0x4444c1c22c88040000808004444888889c0e0708b3103331330330202001111222222222222b03c040708b40205040302001111222222720b500080000004000000000c000001000000080,
  0x323448004000044408445c0e2348408880880404000044408484848446c0f0108d30202040601000011102111700b500080000004000000000c000001000000081,
  0x1111313c922701052320011121010213273b4883b8ce0980028a8c004444444444444444448acee3bc863020a001112101021327602140b400080000022000000000c000001000000440,
  0x12685404040049a1588c808cd4800448884c8c889c8408c1226d0541512008286d0004c4c488c88cccc8c4c4ec230101215c9d5030a001000112221323222720b400443af9200000500000c000001000000441,
  0x49a15011100138c562302022420011232133332373c0842d89b41126404a3aa1b40012121223223333323332b2d80415c9d4030a001000112321333323740b4004fde36200000500000c000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v17 : b17.all Entry.accept := by decide +kernel

def b18 := [
  0x1268540044562688c040444800000044440001c9a08485818490800448884c8c4c4c4c48446c22010573030a011600000011110000700b400622303200000500000c000001000000441,
  0x4444c4f3c49c04c8408004444408480c9cf23ccbb3331401121230000000011101000000000b2ecef20202001111102120327000160b4006b9a72200000500000c000001000000441,
  0x1268540444004e31588c008044800444440848085cf42848488c08080044408480080044408482ca12a80430300001500111110212021720b4007000a4200000500000c000001000000441,
  0x111133d48b2221200020112121010121273d88c22cc4088404c0cc0448448884804044444446c170108b30207021201121210101212710b400778ced200000500000c000001000000441,
  0x33dc5c440400000044444001cb33e08c08205c80000040048408880c40002cb33e00430200000000111110007201130b400907780200000500000c000001000000441,
  0x33dc5c044400040044444041cf91c48e418840800448880c880c4c8c8c08acfa3ec0430204000100111110107201180b40093f0ae200000500000c000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v18 : b18.all Entry.accept := by decide +kernel

def b19 := [
  0x323448004000044408445cf623484088c0c80448448884804044444446c170108d30207011301000011102111700b400aeb889200000500000c000001000000441,
  0x10c44c040404008fc0c488448008800448888894092f43f31131414b0b30112232233222020321223b02c0803c3f403011a0011230011222222520b400000600321000000000d80000000c006421,
  0x111130f483223140112001111101010101083f4fe21405a1920000001110212020203111b30c4320200160011111010101010890b300900000021000000000d800012000000420,
  0x8ff13010100010034008b22220101201121132301a22cc4c0c441818c080800044840888888884ac040688b30301012400110035011211330b40000033bbc80010000012000000000106020,
  0x23fc4c4404004400d0122c880808088044804d0240c8b31013707b0b30100111111111100111111b4108b2030202250012003a011201320b400000a564800010000012000000000106020,
  0x113c5c00448713c9408004080048713c4a3320242520011111111521432210c4c0c445c1cc00448884c8c508c508c88ac050d0863040a001302170011111111500b500000600042000000001200000000c000840,
  0x113c5c04040044f21c9408004080044f21c963320242420011111111525905210c4094444808c00448884c8c508c508c88ace70d0863040a001302170011111111580b500000600042000000001200000000c000841].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v19 : b19.all Entry.accept := by decide +kernel

def b20 := [
  0x44915010100121230c449128ccc94040000c084c4444094230c849129044a4040000c0d000448884c8c508c508c88ac330d04c3030a001313370213111102520b402a28db5f90005100001200000000c080040,
  0x1124540404004848c311244a333340200123001312121050c849264234101000002212440011232133314331433323b014230d04c4030a001111370013121210500b402a4a90bb90005100001200000000c080040,
  0x13384c00c4004444ccf4188885100c800444400015070648404840480448484040408880c8c88ac02088193030a010101300011110000530b403154d40090005100001200000000c080040,
  0x4ce130031001111333d062221440320011110000541c192101300020100111021212110001111b4201920308010101310011110000520b400000604002000000001200000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v20 : b20.all Entry.accept := by decide +kernel

def b21 := [
  0x1328500004484e32c8c4044044840408484c9ccc038cb31818131b1b30012102132323232323122b03c0432c1b40300122701121010212132740b3000800003010000000012000001000006021,
  0x509140101000020c4d3230210002010120c50a34cc8088444404c084c90b3550a34d0408a4244040010044844888484c88004484ad0c434d330403180000270101220213250b5000001589100008000014400000000012420,
  0x509140101000020c4d3230210002010120c4d434cc8088444404c084c90b354d434d0408880a82ac2d0044848484088888004484ad0c018d330403170000280101220213250b5000002194200008000014400000000012420,
  0x509140101000020c4d3230210002010120c4d434cc80c0040000c080890b438d434d0404a42480ac2d00448484440848884c8c88ad0f018d330403110000270101230202240b5000002d9f300008000014400000000012420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v21 : b21.all Entry.accept := by decide +kernel

def b22 := [
  0x1424500404000083134c8c08400080404831350d33202211110130213242cd5350d341010808909b0b40112232233332300021313b0140603cd3404031a0000250101220213270b50000039aa400008000014400000000012420,
  0x1424500404000083134c8c08400080404831428d33203002000030101242d0a438d341017101404b0b40100111021212121212101b440d3204031200002a0202240101230b5000006e6f880008000014400000000012420,
  0x509140101000020c4d3230210002010120c4d434cc80840c0000c04488d43550b34d05011c1c042c2d0044848484088888888480ac0803cd3304011a0000290301230112220b5000000009210000000014400000000012421,
  0x8d313001012350d3220200002010000111153500934cc440405a424c04484044408444448884cac0b020d330300020202240100001111530b500000600303000000001440000000c006061,
  0x8d313001012428d3220200002010000111154291134cc5818056c2cc04484084848084c884044ac17020d330301130201220100001111560b400000600321000000001440000000c006421,
  0x1111101054483a2211202020011222210102121844c1a0ecc60a246e8a8c044840848080c480c4c486c3c0203f30200020011222210102121860b4009000000030000000014400012000000061].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v22 : b22.all Entry.accept := by decide +kernel

def b23 := [
  0x431130021001123f069223134022001110212021101082f41a2101083520113131210222222221223b06c1a03c3f403011a0011102120211010850b3009000000210000000014400012000000420,
  0x545048040400444084808400021150688580ec6c80800444084c8c5090904cac170683f30201120011102120210000880b3021649e5f910201000014400012000000421,
  0x4444444546945888c5a02080400444440848402117458854584448000448408880c4c4884042d184580630200130100111110212100810b3077af458cf10201000014400012000000421,
  0x111912200100111021203130313021a4691b2150760b20011102120203130313121b4711d20200111021203130313021aa0b2b00000000010000000014a01600000000020,
  0x2478548044004444c3147c8cc504408004400011201bc86862c6c80048408844884488448886d211bd2230309001100004a00110000470b4000003de89d0020000016800000001400040,
  0x2478548044004444c3147c8cc504408004400011201bc85c564648004840884488448844884ac021bd2230309001100004a00110000470b40000085199d0020000016800000001400040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v23 : b23.all Entry.accept := by decide +kernel

def b24 := [
  0x5231301110011000044912522111403200111110005499272191b90920011102110212020310011b4a12920300111000480011111000540b3000003c1158004000001680000000ca00020,
  0x5231301110011000044a92b223140002001100000154b12d2160690720011102111100100001111b4b92f203001110004a0011000001570b300000a6dad8004000001680000000ca00020,
  0x44f17001121c4f250200002010001321c1e13ccc0c08488004848c1e07c4f12d04041454c0dc1d000448884c8c8c8c8c8c88ac04080863040a001703010336001212300b5000000080220000000018000000000100440,
  0x4da190101001368db270200002011368dc36cd40c0080000c044da370dd36d0c4840c00800410000400cdc374db04905011414040c004848448884c8c888484ac04048df3050a031000120038000100320b5000003de2000010000018000000000100441,
  0x4da19001136cda270100002021370db368d4080040000c0c4dd370db3690c4840c00800010040004cdc36c233690480808d818c00448884c8c508c508c486c030dcdf3050a031001020133010001370b500000727a400010000018000000000100441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v24 : b24.all Entry.accept := by decide +kernel

def b25 := [
  0x5301401010014c01e23010123200110034c4cf234c80c004c404c040448d3133c8e23504848040000c0d0044848484840404848484ac044c88d3040a031300120036010112300b500001c3e0800010000018000000000100441,
  0x44f17011100121c4925020010200121c49220cc888484080c00444408004445c8808c123140463911130012121122213232221212b08c04048864040a021000111102001111720b401502ca20000005000018000001000000440,
  0x44f17011100121c4925010000202122087124cc040444848c00000004000001c4908485818490800448884c8c4c4c4c48446c22010863040a011600000001000000700b401b1f9320000005000018000001000000440,
  0x113c5c04440044921c94080000804449128873300151701230011222100112272e4e5048c4080c98000c0448408484844084848406d330101230409021000112221001122710b401502ca20000005000018000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v25 : b25.all Entry.accept := by decide +kernel

def b26 := [
  0x44f17011100121c4925010000202122087124cc040444c4cc00000000444001c494d085818490800448884c8c4c4c4c48446d35010863040a011800000000111000710b401c494f20000005000018000001000000441,
  0x11384c0404004400ce822c88081010804000448484005ce80388b3101003230330112121212101012121212b03c0402c8b4030a021201000112121001710b401d794b20000005000018000001000000441,
  0x11384c0404004400ce823488484404804000044888489ce80388d3101003230330112121212101012121212b03c0402c8d4030a021301000011222122700b4021432000000005000018000001000000441,
  0x234c4c004048d434c888080008040044408444444601a34c840410108080404000044444444484ac1b068d330300010100111021111111830b400900000003000000001e600012000000060,
  0x1328500004484e32c8c08084c8000800c4e0e88b32022013101301122330ec8c0688b41121707616a0a40213112323213333232313b0103c0688b40401012800110030011223370b4000000083010000000024000000000106021].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v26 : b26.all Entry.accept := by decide +kernel

def b27 := [
  0x5361500114dd362401000020214e1374d8cc0c0080000c045384dd394d9084040c0080001004004444055374e4194d904c0dc1c0400010080044448884c8c508c88ac020653630506031402100100111101530b500000600042000000002400000000c000841,
  0x4444c763388c0c00808004444c763387733d088544041000c1000448884c947733c78064d05172920202001000050301001123213333213313b00878064d040300031414310011222132550b400000a92240005000002400000000c080040,
  0x44f17001121c4f252221001111313c3138ccc040890444c0044884089432210233111170712430011232133314331433323b014230d0864040a000100370011221022500b400000b6a510005000002400000000c080040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v27 : b27.all Entry.accept := by decide +kernel

def b28 := [
  0xd3a15010100110034ed3c232152002001111102154f53e2150461620000111010102120211100b4fd4020300010011360011111021580b400000bdf510005000002400000000c080040,
  0x113c5c00448713c940804048044840ce30c44f3321510120011222132508c32210c44a4445c1cc00448884c8c508c508c88ac330d0863040a020002370011222132520b400000c57510005000002400000000c080040,
  0xd411301010000003505422201102020011110000550943064c4854040000c080044408880c8c880c84ac0250c1930304020202300011110000520b400000a92240005000002400000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v28 : b28.all Entry.accept := by decide +kernel

def b29 := [
  0x1111312544250210002010001351546510cc444040484c08004400495475194431919111b1b30000000011110000111000b5114020303011210300200110012510b400000bdf510005000002400000000c080041,
  0x113c5c00444913c944080008044804d485244f3332121502530011222132552832210c60a8445c1cc00448884c8c508c508c88ad4b0d0863040a020002370011222132520b400000c57510005000002400000000c080041,
  0x44f17011100121c4925213012200110035314d232045052010011101155394d2160470620000111021202110211100b3883720400000100350100111011580b4000020af510005000002400000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v29 : b29.all Entry.accept := by decide +kernel

def b30 := [
  0x113c5c04040044f21c940804048044840c880c4873342431452530011020100521c3208cc4491414044c004840888888408840884ad4f08c3430406000200340011020100500b4000042b7510005000002400000000c080041,
  0x23fc4c0404000400d0022c88c04000804484488808849c0e0688b3103211060630202000112102222222212b03c040688b40301012401121122202212730b3000800003010000000024000001000006020,
  0x23fc4c0404004400d5022c89454000804484488808849d510688b3150881890930213122321322121322122b348040688b40301012401121122202212790b3000007fc0080100000024000001000006021,
  0x8ff13110100010033fc8b2210240420100011212111175495322cc6060081818c0448000804080408000806d545548b303010227010001121211117a0b3000012000000100000024000001000006021].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v30 : b30.all Entry.accept := by decide +kernel

def b31 := [
  0x55615001155d562402001020000255d5834ccc0840c0000c04489583507734d080841004c8001004488d408cd51e0d35130302400001020250213131000122322333323b008331e0d340503140000270314210112250b5000008080200008000028800000000012420,
  0x55615010100155957240200102000025615734ccc0c0084000c040495855cd434d080c41000800010044c957354d41e0d351111202a0a01000050213112312231310021313b014061e0d340504160000270202220113280b500000b0ac600008000028800000000012420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v31 : b31.all Entry.accept := by decide +kernel

def b32 := [
  0x1558540045575589008004080000957560d333021030000301122560d41dcd342031040020000401132350d51dc7834d4480901084c042c2d4080048408888888848484ad591e0d330502100000290214260113230b500001b9be200008000028800000000012420,
  0x15585404040055655c900800408000095855cd333030022000302012560d455cd342031040020000401132350d555c7834d448090108480400014080048408888888848484ac081e0d3305021100002a0402240113230b5000000009210000000028800000000012421,
  0x50914002100112568d3230210002010125690a34cc8044888404c040804484d55a4295b34d05462022caec2d0040448448884888480848ad5b570d3304011900132201020112135a0b400000c29e98004000002880000000c006420,
  0x50914011100002424d3230200002010125750a34cc80c4080000c04488c480555e3555b34d0589880808400100408040000444448484446d5b014d330401100000280112231201550b4000010bb598004000002880000000c006420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v32 : b32.all Entry.accept := by decide +kernel

def b33 := [
  0x509140101000020c4d3230210002010120c4d434cc80850d1414c04484840054d457d6034d0440448405ac2d0044840444084888488448ad61020d330402120302230112121001540b400001ed9f98004000002880000000c006421,
  0x1424500404000083134c8c08400080404831350d3320100300003011212100253500942cd34150502401080840112232233222022120213b02c0803cd3404011a0301220112121002530b4000025e9498004000002880000000c006421,
  0x10c44c040400444440414fc0e888c90400448884c8c0c04601a0ecbd3162a73701030112232233322032302212b0f00803c3f403001a0011222132303011860b3009000000210000000028800012000000421,
  0x95884a868400004440408480c4404696258c84c06ca8800444084c8c10905490506d644711d30200001110102120311011aa0b2b00000000010000000029401600000000021,
  0x15945c0404040096659494808c0c8040400cc45948c810c4c8004440011671bc8541645c8004844884488448844884ac020dd6830409001110004a00111000470b4000000a0002000000002d000000001400040,
  0x35a44c44840000444116a5ac888510548004440408556c4b486056014800448880c5090149090902d2e5b52f303001110004a0011101021550b300000650001000000002d00000000ca00020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v33 : b33.all Entry.accept := by decide +kernel

def b34 := [
  0x14d8540404005364dc900800008045364e13733010030020300110034e1374e48d42040023010000402021334e13723939235454540400008488094080800444840888888884ac044e48d30504041600110037020213300b5000000080220000000030000000000100441,
  0x44f17011100121c49250200002010001321c1e124cc848080040c00448840888041c1f12c233151570713530011222132323232323222b08c04080864040a011700112210222010700b4000800000220000000030000001000000440,
  0x1368640404004da36c9c0800008044da370db350300100003021368dd370db431210200302224001111220011117370db08c124150543801030012121122213232221212b08c04048df4050a031000111122001111720b40540b2880000005000030000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v34 : b34.all Entry.accept := by decide +kernel

def b35 := [
  0x1368640404004da36c9c0800008044da370db350300100003021368dd370db4320200002010140101001111010173702136cc5818088000c00448884c8c4c4c4c48446c22010df3050a021601010011110101700b406ecea480000005000030000001000000441,
  0x5301401110013381e230101232001100333d31234c8050855c1cc040000448880c5cf65b88d3103261730330112231212101012121212b05c044c88d4040a021301000011222031700b407f186920000005000030000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v35 : b35.all Entry.accept := by decide +kernel

def b36 := [
  0x5301401010014c01e230200102001200333c1e22cc8044080000c04000404484005c1e5b88b3121261730330112231212101012121212b05c044c88b4040a021201000101121001710b4080580f20000005000030000001000000441,
  0x5301401110013381e230100202001100307931234c8818080000c04000044888445d310388d3121213330330112121212101012121212b03c044c88d4040a021301000011222111700b4081994520000005000030000001000000441].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v36 : b36.all Entry.accept := by decide +kernel

def b37 := [
  0x96f140010125c16f23010020200110035c57222cc84c0040808c084c08d732317222d04040002c6d01100808000448408884c8888ac045c88b30401012400110035021302320b400001d19a080010000036000000000106020,
  0x96f140010125c16f23010020200110035c57222cc84c0040808c084c08d732317222d040a0406c6ec2d00808000448408884c8888ad745c88b30401012600110035021302300b400005d088800010000036000000000106020,
  0x113c5c04040044f21c944880808004444c875d43133023125200111111222132312190c474210c4c8c451c24c00448884c8c508c508c486c750c0863040a001111112221323121970b30a000000002000000003c000140000000040,
  0x8d3130010000111150e8d3220247072011200001212111180683b34cc4089898000c0448408440844444444446c3c020d330300010112000012121111830b400900000003000000003cc00012000000061].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v37 : b37.all Entry.accept := by decide +kernel

def b38 := [
  0x509140101000020c4d3230210002010120c50a34cc8050406020c040044408484840617634c8448c00080404484844888840080406d7706cd330401160100111021212101880b300002cda764020000003cc00012000000420,
  0x509140101000020c4d3230221012020123503134cc8808080000c04484084c884884610b068d33101002090930113131212121200020203b06c1a03cd3404021a0112102132212211860b300003749904020000003cc00012000000420,
  0x8d3130010000111155e0d3220210002011210213231310184601a34cc5420444404c080404484088444444888ac17068d330302100112102132313101890b300900000021000000003cc00012000000421,
  0x113c5c0040004d7913c948880408000400d7913d7a3302401020230112232233559c322117a4112111170732740011232133314331433323b0157a0d0864040a000100370112232233500b400000604002000000004800000000c080040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v38 : b38.all Entry.accept := by decide +kernel

def b39 := [
  0x44f17110100110035ed44251200002010001351431510cc0c0080c50c00004c00015450c5440c90441004c08141500400004444480400448886d442003230400020102320000130000530b40073c4b9800004100004800000000c080041,
  0x4da190101001368db270200002011368dc36cd4444040000c080008c31370db330324241113001302030050c8dc36c234101000070702240011232133314331433323b014230d0df4050a000100370013020300500b400874381800004100004800000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v39 : b39.all Entry.accept := by decide +kernel

def b40 := [
  0x1368640404004da36c9c0800008044da370db35111010000302000230c4dc36ccc0c4040000c084c4408094230c8dc36d0409c040001c1d000448884c8c508c508c88ac330d0df3050a030003370213110202520b400def211800004100004800000000c080041,
  0x44f170101000100313d44253230002010001313d45510cd090041414c0c0044484d57c13d4551105c9d81a0a28a9000444444444444448884cad440dc863040a011310360300111213580b400f9b4a9800004100004800000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v40 : b40.all Entry.accept := by decide +kernel

def b41 := [
  0x44f170101001100321d7925010222200110035e4885e8cc0c0080c0cc040c080c055792217d5e904040c0e46686900048484848448884c8c88ad7e5e8863040a001200360103020301580b4011d0bb9800004100004800000000c080041,
  0x4ca14000112138cb23020213200020031383a22cc840c454000c04488c8880cc49c3b0381a22d0448410185a8290084c448c8c84cccc8c8c4ec0f0103c0688b50401012801122322203312770b3000800003010000000048000001000006021].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v41 : b41.all Entry.accept := by decide +kernel

def b42 := [
  0x15fc580045565fc9408000080455655d7f3403002001030000256157600d343040232022101402012561573518034d481041400c004000140850957354d41e18034d8448480a82808004000180c504890848cd0000c5052c0501878600d350605150000270301220214280b50000256b8400008000051000000000012420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v42 : b42.all Entry.accept := by decide +kernel

def b43 := [
  0x15fc580045795fc940840408005815fd57340300200103000026058055cd3430400310210004010126058055cd434d480481000c00800014045498260157350d534d85caa0adc6202282ac2d80448484084c8808844884ad83014d330603130000290202210115280b5000073bb0400008000051000000000012420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v43 : b43.all Entry.accept := by decide +kernel

def b44 := [
  0x15fc580045565fc9408000080455655d7f3403002001030000256157600d34304003102100040101256157600d434d480881400c0040405408509571e180354d434d8449408a06480a8280018044848004840848484c84ad84018d330605130000280101220214260b50000256b8400008000051000000000012421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v44 : b44.all Entry.accept := by decide +kernel

def b45 := [
  0x15fc580045565fc940840008045816157f340300200103000026057a600d343040020032101403012604d45e98034d480c814008004000140c508d4608d55e98034d84809051011c5c0400018080048408888888848484ac08600d3306021100002a0501240314230b5000160160400008000051000000000012421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v45 : b45.all Entry.accept := by decide +kernel

def b46 := [
  0x55615001155d562402001020000255d5834ccc0480c0000c04489581dcd434d0804c0c0081415004004440854773518634d04c64c0c04000100800444084c8c8c509088ac02618d330503150213210100111021560b40000072db00000800005100000000c006420,
  0x556150101001559572402200020102234d5855ccc0800400c0c0c0087734d5855d08080800444c8d000448c8c8d58755d881e10408000080901100448408884848480888806d890187830502150302210011232323580b400000c792c0000800005100000000c006420,
  0x55615010100155957240200102000025615734ccc0c0084000c040495855cd434d080444c00814150040044400558a3518b34d040844054880010044840848480c4c4840406d8c020d330503160201220100111001590b400000c792c0000800005100000000c006421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v46 : b46.all Entry.accept := by decide +kernel

def b47 := [
  0x55615010100155957240200102000025615734ccc0c0088000c08049583515734d080401000800010044c4c400d4d4025571e0d35110102611101090950213101210222122231223b02c081e0d340502120402230113131003540b400001338c00000800005100000000c006421,
  0x14d8540404005364dc900800408005364dd3833010030020300110034dd384e48d4230603001000040200001122222274e00e4e48d4151503221220240202001112102222222212b03c044e48d40504031602000011222222700b4000800000220000000060000001000000441,
  0x58d150111001126398f240200112000026398f640cc4408c8c84c004400d8f6459222d088cc504cc44050044848d9164c8c0ec8b5160401050552710150113112323232321000303b0103b6508b40504012100112333011212370b400000008301000000006c000000000106021,
  0x98e140121000025c19023010020200110036417222cc9048040000c08004448408849c0e5c88b31236b1b40430202000112102221322222b03c045c88b40401012402001112102212720b300080000301000000006c000001000006020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v47 : b47.all Entry.accept := by decide +kernel

def b48 := [
  0x25bc50044400449706548c4400808004400d956448b3212042270730100111111001176599722cc60a4480000c0404000404484844000406d980108b30402012101001111110011760b3000061663c8010000006c000001000006021,
  0x96f140121000025c0ff2310121320011103649722231500020112112220310276659a5c8c6464002c2cc044840884084848488888ad9866d7230400002501121122203102700b30000c760200010000006c000001000006021,
  0x44f17011100112487250151102000011102100007670c42322342520011111122213232229314c6210c6062495c24c00448884c8c48444444446cc70c0863040a001111112221323222970b30a0000000020000000078000140000000040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v48 : b48.all Entry.accept := by decide +kernel

def b49 := [
  0x4da190101001368db270100002021370da36cd4484080000c040004cda0c4db33808015101301011210211101011290c47436cc4c8c049c1cc00448884c8c508c508c486c750c0df3050a010112102111010112970b30000e79a0000400000078000140000000041,
  0x44f1700111244f2510020120011110000111176759e23412918200001110212120111093159f21909a1820011101110102120200000b6803020407000011102121201110950b30001c584a000400000078000140000000041,
  0x1424500084004495a34c8c085414804484840055a1688d33212101200030200111021322132868da234cc4484080000c0404484840444088844406da206cd330402100200111021322132810b3009000000210000000079800012000000420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v49 : b49.all Entry.accept := by decide +kernel

def b50 := [
  0x1424500404000083134c8c084000804000044454310e8d3320100326063011223223320030280683b42cd34103143401080840112232233322032120202b0f00803cd3404011a0112232233200302860b3009000000210000000079800012000000421,
  0x5361500114dd3624020000201000134dc764d8cc0800c0000c044804c764e4774d9080841000c0001004484004055391dc78065365170732702001000050300111123213331433323b008780653640506031403300112100101530b400000604002000000009000000000c080041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v50 : b50.all Entry.accept := by decide +kernel

def b51 := [
  0x16905c0045a5690980400008085a6695a4350300100003021699a7695a444040030020010400002699a7695a834d4c1401000c4040001408089a669da5351a834d881081800c0080040001810549a76a4d5694d46a0d37161631330321220201000070213130000122322333323b014066a0d340706110000280202230415240b5000095ae10000080000a2000000000012421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v51 : b51.all Entry.accept := by decide +kernel

def b52 := [
  0x5a4170011695a4260100002021699a5690d40c0080000c045a6695a7691101000c0080041000009a6695a76a0d353050041020010000503032699a5351a76a0d362032060050020010000603142694d46a4d569da834dc4848809051011c5c040001c080048408888888848484ac086a0d3307021100002a0505240314230b50003634a10000080000a2000000000012421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v52 : b52.all Entry.accept := by decide +kernel

def b53 := [
  0x26a854004049ab6a890080000804049ab6b1aa33030020000300001136adac6b5ae42130040010000402131236b1af6c1ad6b94605c0400008488094080804004840888888884ac046b5ae30504042200001138021312310b40000000830100000000a2000000000106020,
  0x15fc580045795fc9408004480057955d85340300200103000025e5575e8d3430410310200004010125e5575e8d434d481010cc0c4080001404504000055b16c8d46ccd35161733310103200050112122323201210011212b6d005018d340603160201220114100001570b40000060032100000000a200000000c006420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v53 : b53.all Entry.accept := by decide +kernel

def b54 := [
  0x57f1600115e57f2502001020015e57f55cd00c0080040c00009796015734d0c1040c40840010040497960157428d3520322301440200005011310111156298b4280934d4409848880ac6ec2d40800448880c50908c5084ad83024d330604130202210113101111550b4025a589600000410000a200000000c006421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v54 : b54.all Entry.accept := by decide +kernel

def b55 := [
  0x57f1601010015fd792502101120016158155cd00c0080040c000097a6055734d0c1000c00840010040497a60557428d35222002204003000050112001111555d0a6d5b334d44089c1d495c6d8194044840448880c4c884044adb4020d330602160301220112001111530b40273f99600000410000a200000000c006421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v55 : b55.all Entry.accept := by decide +kernel

def b56 := [
  0x15fc580045795fc940800008045796157f340300200103000025e57a600d3432420200321014030125e4d45e98034d4881050408004000140c00444c4d4d40257a600d35110102532831390950213101122202233220213b02c08600d340602130401220300111313540b402f2a2e600000410000a200000000c006421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v56 : b56.all Entry.accept := by decide +kernel

def b57 := [
  0x58d150101000023298e240022112001226d970640cc888848cc0c004488db76e19122d090cd4d04c4405004484840404849d910383b22d0581191949c4050044c448c8c8c8c84000c0ec0f0103b6508b50503012101121210101212770b30008000030100000000d8000001000006021,
  0x5b91501010016e5572412000020201120146e9b955ccc0c0080048c000044411ba6e5576ed090500c0080c00444040055576edbc6f505c5cc1804000100800444084c8c8c109088ac026f1bd30502021312450011101001590b30000065000100000000e100000000ca00020,
  0x1368640404004da36c9c0800008044da370db352020001013010100111101017310db2332490920100112221323222219314c636cc5859c91c1cc00448884c8c48444444446cc70c0df3050a010011222132322221970b30a00000000200000000f0000140000000041,
  0x15fc5804040057f55894084044800557605853403002001030000255d815e8d34304102001000040303255cd46057a34d4888880901c0800014040044888444444617a068d331212a38a0a30301121212122310020203b06c1a600d340602140100112221111111870b30090000002100000000f3000012000000420,
  0x1110212056f9bf2331811120011102120203130209701c122405908200111110212031304140a709c32170b90720011102110211021111010b711c520300111110212031304140a10b2b000000000100000000f7801600000000020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v57 : b57.all Entry.accept := by decide +kernel

def b58 := [
  0x5c616011100002719aa25021010200002719aa71cd00084c4444c00489aa721c77250c404848cc4c850004440dca72c3a6b508848cccc4c4050080804dcb6bc3a6b5044444064650110080800004488888888888ac040e9ad30601132300111038020201310b4000000083010000000144000000000106021,
  0x5a4170011695a4260100002021699a5690d40c0080000c045a6695a7691101000c0080041000009a6695a76a0d353050041020010000503032699a5351a76a0d362204050040020010000603001113135694d4025a76a0d36111110102661691990960213101210221212232233b02c086a0d340702120404240300111313530b400000600321000000014400000000c006421,
  0x26a854004049ab6a890080000804049ab6b1aa33030020000300001136adac6b5ae4241303001000040200111022222276b00e6b5ae4181703221220240202010012102222222212b03c046b5ae40503032202001110222222710b3000800003010000000144000001000006020,
  0x9aa1500101271daa2402001020000271daa724cc0c0088040c000008dc76a9c96b5084044840c8001004484048404445dcc6bc486b5040900024a501100404000044888484c8c4c6dcd011ad30501132101121012101111700b3000800003010000000144000001000006021,
  0x44f17002100111111115739cf25002314200121021212211747dcf740cd04584dc50c0044408480808080825207448649e8a88004444444448484848484ac6f488863040a001110212020202020980b30a0000000020000000168000140000000040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v58 : b58.all Entry.accept := by decide +kernel

def b59 := [
  0x16e4540040404dd26e49085104c8000044411d37508c8900408000044011d5759d732322524111300000000025761d76f4c544e020000c044848400048408840884ac0231dbd30501011201450000000002570b30000065000100000001c200000000ca00020,
  0x5b91500101013765b92431241420000000146e5da234231122000011114755d7758c8c48485450c00000000055d7761bd31505617b0b30100111021212031102111b76dbd20501011212430000000001590b30000065000100000001c200000000ca00021,
  0x15fc5804040057f5e49408004080057f5e5813403002001030000260179604d343013435220505401000011115689dc774d342324212716000401121211100002018779df34cc5458c8c000c080448448888800004044adb4068d330601180112121110000201860b30090000002100000001e6000012000000420].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v59 : b59.all Entry.accept := by decide +kernel

def b60 := [
  0x5a4170011695a4260200002011695a6690d40c0080000c045a5699a7691101000c0080041000009a5699a76a0d353051030020010000504042694d4699a76a0d36221220250703001000060200112222221212869c1a6a0d34161602041440440302020000121212121313b06c1a6a0d340703110200112222221212830b3000c7bc840002000001e6000012000000421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v60 : b60.all Entry.accept := by decide +kernel

def b61 := [
  0x15fc5804040057f55894084044800557605853403002001030000255d815e8d3432130300100004020000121256043a5e8d3424060300200004010300121313111180e97a0ecd34173771703000040200121022222222121212b0ec08600d340602110103001213131111830b30018b3fa24002000001e6000012000000421].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v61 : b61.all Entry.accept := by decide +kernel

def b62 := [
  0x5e0170111001785e226020011200002785e26a8d40c4080040c00009e1789aa71d104844c4844c00489aa78de47950c4048480c00810004440de4795e66b5088c8ccc444001008080cde56bde66b505c5c406c6cc0d0080800004488888888888ac04799ad30701132300111038020203310b4000000083010000000288000000000106020,
  0x171858044400009c66a894084040800009c66a9c7340021311113001226a9c871dc94310121233132140011103729cb0e9ad42313636616101402000012112212772c0e0e9ad4111103391940440202000011222222222222b03c040e9ad40601132302000012112212710b3000800003010000000288000001000006021,
  0x4444d6579c9c484404484040495e87a5e7352123032020011221212127521e979ccd008c4e060c00444040404084400256774485c5e8a08004444484848484848484ac375a0863040a001110101010211000980b30a00000000200000002d0000140000000040].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v62 : b62.all Entry.accept := by decide +kernel

def b63 := [
  0x1368640404004da36c9c4040008040044440551e36c94c48808800448884c8c889c3147cdd3300312051530012111010222020009480dd1bcc609a0228a8c004444444448484848484ac6f488df3050a001211101022202000980b30025ba7fa0004000002d0000140000000041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v63 : b63.all Entry.accept := by decide +kernel

def b64 := [
  0xdea170121010000000157adea2561570720100001110111177b1ea23715818200111010101021100097b46f21919b0b20100111011101010100000b7b86f204080011101010102110009a0b3003fc6a680004000002d0000140000000041].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v64 : b64.all Entry.accept := by decide +kernel

def b65 := [
  0xdef15010100000037bdf02412201020000121047c5f07c8cc0c0488000c040448491f175df37c908c480c0081451000000000055d77cdf46f50602245c040001008004440888880c840884ac027d1bd30502021313460000000001590b300000650001000000038400000000ca00021,
  0x5a4170011695a4260200002011695a6690d40c0080000c045a5699a7691101000c0080041000009a5699a76a0d3532130400200100005030000131356983a69da834d49018110081c5dc1d40c50004450504c4e01a0eda76a0d35103263661601000050213102210221212121212b0f0086a0d340702110314001114141313830b30090000002100000003cc000012000000421,
  0x17d4600404005f57d89c0800408005f57d9f7360310200103001327e1f67ddf9450400310200004010127e1f67ddc77e5501401000c804000140c089f87d9ac7ddc77e58c8441401000c0080c4d8000000df66b1f771df9235884c4140100cc80400018080808dac7ddfa239f923585c26060040000c4cc0d8080800444088888888888ac047e48d30805042500000036020202310b4000000083010000000510000000000106021,
  0x5e0170101001781e126021010200002781e16a8d4484040800489fb6a9fc340300222001126a9e37f5e543101212030020400111037f5e5799ad4251573701000040200001211221277940e799ad41717134b1b30340202000011222222222222b03c04799ad40701132302000012112212710b3000800003010000000510000001000006020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v65 : b65.all Entry.accept := by decide +kernel

def b66 := [
  0x17805c0444005e178898080000800049e1789fe35012030000301122789fb6adfe44041031020011400002789fb6adfe6b14c4841000c0c8c4454000048dfb6adfe6b1ae5233360603052570750101130000111177f9ac7fdae41515707617b0b40112231212000012121212b34804801ae40702022301011300001111780b3000800003010000000510000001000006021,
  0x4da1900100013594da2701000020201000102559965368d5858040000c08080400044809cc4594da333074243133001122202032202000959cde1bcc585a0228a0c004444484848484848484ac375a0df3050a001122202032202000980b30a00000000200000005a0000140000000041,
  0x17d4600404005f57d89c0800408005f57d9f7360310200103001327e1f67ddf9450400310100004020227e1f671df77e5501401000c0088001408049f87d9c76b1f77e58c8441401000c0080c4d8000000df671dac7ddf9235890518541000c0040001808000048408849dac7dc0e7e48d5170981803331330350202001110222222222222b03c047e48d40804032502000012102212710b3000800003010000000a20000001000006021,
  0x1110212020317806022460611520011101110212010880e0423314809200111111102120313198160622606713200111021203130202121a81e082171890920011102121203130000011b8260a20400111021203130202121a80b2b00000000010000000b9a001600000000020].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v66 : b66.all Entry.accept := by decide +kernel

def b67 := [
  0xa0b170010128320b26020011201000038315682cd48040c0080c004444d5682d5783510008c440c00810004440011578360e83d0cc904800c000100448040520e8421183d08c4c0c0081451000004404056108461284d064628680400010080000484488448844884ac0284a1330702130202470000110101590b3000006500010000001fa400000000ca00020,
  0x18506004440044a155949c88404080400a1685d65360101112010012385e18594d4848c8cc4cc000000e18596193421231342430000000048661483ccc810c4c080c0044400120f86a113230342401030012100000586e11848c5456426c2cc044848000048408840884ac025a212308011211014a0012100000580b3000006500010000003f4800000000ca00020,
  0x61418011100112855652722101020100285a17594d80404448040048e1786165352123233133000000386165864d0848c4d090c000000012198520f33204313020300111000483e1a844c8c0d090040c004840000161b8461231517a0a00030101010000111021102111b8721220801121101490012100000580b3000006500010000003f4800000000ca00021,
  0x61d19001187a1d2801002020200287e1e874dc0800c0000c0c04a2087e1e875181000c004008100c0800e208861f87a1d55212040030313000502020138861f7c21e87550848c4c0c00810514000000011f087a1d83d0c810c4c0c008100044400121d83e2284508c0d0540c00810004404040562284623891060228640400010080004484488448844884ac0288e2430902131202470011010101590b3000006500010000007e9000000000ca00021].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v67 : b67.all Entry.accept := by decide +kernel

def b68 := [
  0x2894640444040000e26894a008444080804000122789a25370310210113030201000058a22789a2546041031021110404030201000068a62889e26895541441040c4084045414100c08040001e2a8a62889e26895901841441040c408444181814100c0804000222b8aa298a22789a2573201302403504605706807700111111111111111198b22d2291a908200110000000000000000a8ba2f21a19b1b20000010101010101010101b8be3020900110000000000000000aa0b2b000000000100007233f0001600000000020,
  0x18c468040404008da8c4a40800408080400e3236a3138030020010303020100436e3236a31470400300200104040302010058ccdb8c8da8c5581401000c0080041414100c0804018dc8ccdb8c8da8c5941801401000c008004181814100c080401e343723336e3236a3174070060050040030020010707060504030201008376343723336e3236a3183202303404505606707808909801010101010101010098d6312280a919200111000000000000000a8922f21909b1a20001010101010101010101b8da3720a00111000000000000000aa0b2b00000000010000e467e0001600000000021].map entry

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem v68 : b68.all Entry.accept := by decide +kernel

def catalog : List Entry :=
  ((((((b1 ++ b2) ++ (b3 ++ b4)) ++ ((b5 ++ b6) ++ (b7 ++ b8))) ++ (((b9 ++ b10) ++ (b11 ++ b12)) ++ ((b13 ++ b14) ++ (b15 ++ (b16 ++ b17))))) ++ ((((b18 ++ b19) ++ (b20 ++ b21)) ++ ((b22 ++ b23) ++ (b24 ++ b25))) ++ (((b26 ++ b27) ++ (b28 ++ b29)) ++ ((b30 ++ b31) ++ (b32 ++ (b33 ++ b34)))))) ++ (((((b35 ++ b36) ++ (b37 ++ b38)) ++ ((b39 ++ b40) ++ (b41 ++ b42))) ++ (((b43 ++ b44) ++ (b45 ++ b46)) ++ ((b47 ++ b48) ++ (b49 ++ (b50 ++ b51))))) ++ ((((b52 ++ b53) ++ (b54 ++ b55)) ++ ((b56 ++ b57) ++ (b58 ++ b59))) ++ (((b60 ++ b61) ++ (b62 ++ b63)) ++ ((b64 ++ b65) ++ (b66 ++ (b67 ++ b68)))))))

theorem joinOK {xs ys : List Entry} (hx : xs.all Entry.accept = true)
    (hy : ys.all Entry.accept = true) : (xs ++ ys).all Entry.accept = true := by
  rw [List.all_append,hx,hy]
  rfl

theorem catalog_correct : catalog.all Entry.accept = true :=
  (joinOK (joinOK (joinOK (joinOK (joinOK (joinOK v1 v2) (joinOK v3 v4)) (joinOK (joinOK v5 v6) (joinOK v7 v8))) (joinOK (joinOK (joinOK v9 v10) (joinOK v11 v12)) (joinOK (joinOK v13 v14) (joinOK v15 (joinOK v16 v17))))) (joinOK (joinOK (joinOK (joinOK v18 v19) (joinOK v20 v21)) (joinOK (joinOK v22 v23) (joinOK v24 v25))) (joinOK (joinOK (joinOK v26 v27) (joinOK v28 v29)) (joinOK (joinOK v30 v31) (joinOK v32 (joinOK v33 v34)))))) (joinOK (joinOK (joinOK (joinOK (joinOK v35 v36) (joinOK v37 v38)) (joinOK (joinOK v39 v40) (joinOK v41 v42))) (joinOK (joinOK (joinOK v43 v44) (joinOK v45 v46)) (joinOK (joinOK v47 v48) (joinOK v49 (joinOK v50 v51))))) (joinOK (joinOK (joinOK (joinOK v52 v53) (joinOK v54 v55)) (joinOK (joinOK v56 v57) (joinOK v58 v59))) (joinOK (joinOK (joinOK v60 v61) (joinOK v62 v63)) (joinOK (joinOK v64 v65) (joinOK v66 (joinOK v67 v68)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem sorted_catalog : sorted (catalog.map Entry.key) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem catalog_size : catalog.length = 301 := by decide +kernel

theorem lower : 301 ≤ OMA.S_oeis_a002106.a 12 := by
  rw [← catalog_size]
  exact table_bound catalog_correct sorted_catalog

end Twelve

namespace Twelve.Subdegrees

open Equiv MulAction Subgroup

/-! ## A primitive action on twelve letters is doubly transitive

Write d(y) for the subdegree of y relative to zero. Given a nonzero
point z of minimal subdegree m, primitivity says that the stabilizer of
zero together with a transporter to z generate G. Upon right multiplication
by this transporter, the next subdegree divides the previous one times
some positive integer at most m. This follows by counting the orbit of
an ordered pair. The small amount of arithmetic left uses the fact that
the nonzero suborbits partition eleven points.
-/

def rest : Finset X := Finset.univ.erase 0

theorem mem_rest {x : X} : x ∈ rest ↔ x ≠ 0 := by simp [rest]

theorem rest_card : rest.card = 11 := by decide

noncomputable def d (G : GP) (y : X) := (stabilizer G y).relIndex (stabilizer G (0 : X))

noncomputable def block (G : GP) (y : X) : Finset X := by
  classical
  exact (orbit (stabilizer G (0 : X)) y).toFinset

variable (G : GP)

theorem mem_block {x y : X} :
    x ∈ block G y ↔ x ∈ orbit (stabilizer G (0 : X)) y := by
  classical
  simp [block]

theorem belongs (x : X) : x ∈ block G x := (mem_block G).mpr (mem_orbit_self _)

theorem block_eq {x y : X} (h : x ∈ block G y) : block G x = block G y := by
  have he := orbit_eq_iff.mpr ((mem_block G).mp h)
  exact Finset.ext fun i => by rw [mem_block, mem_block, he]

theorem block_disj {x y : X} (h : x ∉ block G y) : Disjoint (block G x) (block G y) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hx hy
  have e := (block_eq G hx).symm.trans (block_eq G hy)
  exact h (e ▸ belongs G x)

theorem inside {x : X} (hx : x ∈ rest) : block G x ⊆ rest := by
  intro y hy
  apply mem_rest.mpr
  rintro rfl
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp ((mem_block G).mp hy)
  have h0 : g • (0 : X) = 0 := g.property
  exact (mem_rest.mp hx) (MulAction.injective g (hg.trans h0.symm))

theorem card_block (x : X) : (block G x).card = d G x := by
  classical
  have he : (stabilizer G x).subgroupOf (stabilizer G (0 : X)) =
      stabilizer (stabilizer G (0 : X)) x := by ext; rfl
  rw [d, relIndex, he, index_stabilizer, Set.ncard_eq_toFinset_card']
  rfl

theorem bounds (x : X) : 0 < d G x ∧ d G x < 12 := by
  rw [← card_block]
  refine ⟨Finset.card_pos.mpr ⟨x,belongs G _⟩,?_⟩
  by_cases h : x = 0
  · rw [card_block,h,d,relIndex_eq_one.mpr le_rfl]; decide
  · have := Finset.card_le_card (inside G (mem_rest.mpr h))
    rw [rest_card] at this
    omega

theorem divides (s : Finset X) (k : ℕ)
    (h : ∀ x ∈ s, block G x ⊆ s ∧ k ∣ d G x) : k ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    obtain ⟨hs,hd⟩ := h x hx
    rw [← Finset.card_sdiff_add_card_eq_card hs,card_block]
    apply dvd_add _ hd
    apply ih _ (Finset.sdiff_ssubset hs ⟨x,belongs G x⟩)
    intro y hy
    obtain ⟨hy,ne⟩ := Finset.mem_sdiff.mp hy
    have hd' := Finset.disjoint_left.mp (block_disj G ne)
    exact ⟨fun z hz => Finset.mem_sdiff.mpr ⟨(h y hy).1 hz,hd' hz⟩,(h y hy).2⟩

theorem room {z : X} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y)
    (y : X) : d G y = 1 ∨ d G y = d G z ∨
      (d G z < d G y ∧ (d G z + d G y = 11 ∨ 2*d G z + d G y ≤ 11)) := by
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy,d]; exact relIndex_eq_one.mpr le_rfl)
  have hy' := mem_rest.mpr hy
  by_cases he : d G y = d G z
  · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr ⟨lt_of_le_of_ne (hm y hy') (Ne.symm he),?_⟩)
  have hdis : y ∉ block G z := by
    intro h
    exact he (by rw [← card_block, ← card_block, block_eq G h])
  let U := block G z ∪ block G y
  have hs : U ⊆ rest := Finset.union_subset (inside G hz) (inside G hy')
  have hc : U.card = d G z + d G y := by
    unfold U
    rw [Finset.card_union_of_disjoint (block_disj G hdis).symm,
      card_block, card_block]
  have eq := Finset.card_sdiff_add_card_eq_card hs
  rw [rest_card, hc] at eq
  rcases (rest \ U).eq_empty_or_nonempty with hn | ⟨x,hx⟩
  · rw [hn,Finset.card_empty] at eq
    omega
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hx
  have hzx := block_disj G (show x ∉ block G z from fun h => hn (Finset.mem_union_left _ h))
  have hyx := block_disj G (show x ∉ block G y from fun h => hn (Finset.mem_union_right _ h))
  have he' : block G x ⊆ rest \ U := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨inside G hr ht,fun h => ?_⟩
    exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hzx ht)
      (Finset.disjoint_left.mp hyx ht)
  have hle := Finset.card_le_card he'
  rw [card_block] at hle
  have := hm x hr
  omega

/-- A change of the marked pair can only introduce an index at most d(z). -/
theorem pair (z : X) (g : G) :
    ∃ k, 0 < k ∧ k ≤ d G z ∧ d G (g • z) ∣ k * d G (g • (0 : X)) := by
  let B := stabilizer G (g • z)
  let C := stabilizer G (g • (0 : X))
  let L := stabilizer G (0 : X)
  have eq : B.relIndex C = d G z := by
    unfold B C d
    rw [stabilizer_smul_eq_stabilizer_map_conj,
      stabilizer_smul_eq_stabilizer_map_conj, relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  have ne : B.relIndex C ≠ 0 := eq.symm ▸ (bounds G z).1.ne'
  refine ⟨B.relIndex (C ⊓ L), Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := B.subgroupOf (C ⊓ L))), ?_, ?_⟩
  · rw [← eq]
    exact relIndex_le_of_le_right (H := B) inf_le_left ne
  · change B.relIndex L ∣ B.relIndex (C ⊓ L) * C.relIndex L
    rw [relIndex_inf_mul_relIndex]
    exact relIndex_dvd_of_le_left L inf_le_left

def allowed (m n : ℕ) : Prop := n = 1 ∨ n = m ∨ (m = 2 ∧ (n = 4 ∨ n = 8))

instance (m n : ℕ) : Decidable (allowed m n) := by unfold allowed; infer_instance

set_option maxHeartbeats 3000000 in
theorem arithmetic : ∀ m i j k : Fin 12, 0 < m.val → allowed m.val i.val →
    (j.val = 1 ∨ j.val = m.val ∨ (m.val < j.val ∧
      (m.val + j.val = 11 ∨ 2*m.val + j.val ≤ 11))) →
    0 < k.val → k.val ≤ m.val → j.val ∣ k.val*i.val → 0 < i.val → allowed m.val j.val := by
  decide +kernel

variable [IsPreprimitive G X]

theorem propagate {z : X} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y) (x : X) :
    allowed (d G z) (d G x) := by
  let H := stabilizer G (0 : X)
  obtain ⟨a,ha⟩ := exists_smul_eq G (0 : X) z
  let S := (H : Set G) ∪ {a}
  have hfull : Subgroup.closure S = ⊤ := by
    apply (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : X)).2
    refine lt_of_le_not_ge (fun g hg => Subgroup.subset_closure (Or.inl hg)) ?_
    intro h
    have h0 : a • (0 : X) = 0 := h (Subgroup.subset_closure (Or.inr rfl))
    exact mem_rest.mp hz (ha.symm.trans h0)
  have hfull' : Submonoid.closure S = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hfull]
    rfl
  obtain ⟨g,rfl⟩ := exists_smul_eq G (0 : X) x
  refine Submonoid.induction_of_closure_eq_top_right
    (motive := fun f : G => allowed (d G z) (d G (f • (0 : X)))) hfull' g ?_ ?_
  · rw [one_smul]
    exact Or.inl (relIndex_eq_one.mpr le_rfl)
  · intro f b hb ih
    rw [mul_smul]
    rcases hb with hb | hb
    · rw [show b • (0 : X) = 0 from hb]
      exact ih
    · have : b = a := hb
      rw [this,ha]
      obtain ⟨k,hk,hle,hd⟩ := pair G z f
      exact arithmetic ⟨_,(bounds G z).2⟩ ⟨_,(bounds G (f • (0 : X))).2⟩
        ⟨_,(bounds G (f • z)).2⟩ ⟨k,lt_of_le_of_lt hle (bounds G z).2⟩
        (bounds G z).1 ih (room G hz hm _) hk hle hd (bounds G _).1

theorem nonregular (h : ∀ x, d G x = 1) : False := by
  have hb : stabilizer G (0 : X) = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact Perm.ext fun x => (show stabilizer G (0 : X) ≤ stabilizer G x from
      relIndex_eq_one.mp (h x)) hg
  have hc := (stabilizer G (0 : X)).card_mul_index
  rw [index_stabilizer_of_transitive, Nat.card_fin, hb, card_bot, one_mul] at hc
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [← hc]; decide)
  have hm := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : X)
  rw [hb] at hm
  have hs : Nat.card (zpowers g) = 2 := (Nat.card_zpowers _).trans hg
  have ht : zpowers g = ⊤ := hm.2 _ (bot_lt_iff_ne_bot.mpr (by
    intro e
    rw [e,card_bot] at hs
    omega))
  rw [ht,card_top] at hs
  omega

theorem eleven : ∃ z ∈ rest, d G z = 11 := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image rest (d G) (Finset.card_pos.mp (by rw [rest_card]; decide))
  have hp := propagate G hz hm
  have h1 : d G z ≠ 1 := by
    intro h
    apply nonregular G
    intro x
    have hx := hp x
    unfold allowed at hx
    omega
  have hd : d G z ∣ rest.card := by
    apply divides G
    intro x hx
    refine ⟨inside G hx,?_⟩
    have h := hm x hx
    have h₀ := (bounds G z).1
    rcases hp x with e | e | ⟨e,f⟩
    · omega
    · rw [e]
    · rw [e]
      rcases f with f | f <;> rw [f] <;> decide
  rw [rest_card] at hd
  exact ⟨z,hz,((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd).resolve_left h1⟩

theorem stabilizer_eleven : 11 ∣ Nat.card (stabilizer G (0 : X)) := by
  obtain ⟨z,_,hz⟩ := eleven G
  have h : d G z ∣ Nat.card (stabilizer G (0 : X)) := relIndex_dvd_card _ _
  exact dvd_trans (dvd_of_eq hz.symm) h

end Twelve.Subdegrees

namespace Twelve.Prim

open Equiv Subgroup MulAction OMA.S_oeis_a002106

/-! ## Arithmetic of the primitive case

The prime normalizer and transfer arguments adapt the degree seven and
eleven proof by @dywsy21. Here we only need an order congruence in
prime degree. We use it for both the degree eleven point stabilizer and
a potential order 56 subgroup in degree seven.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19d7c4b89bc2a08c39e2f0a744f2e9920ded0722/proofs/oeis-a002106.R1.H2.lean

abbrev Sym (n : ℕ) := Perm (Fin n)
abbrev Groups (n : ℕ) := Subgroup (Sym n)
abbrev Alt (n : ℕ) := alternatingGroup (Fin n)

section Groups

variable {G : Type} [Group G]

/-- The cyclic subgroup generated by x. -/
abbrev C (x : G) := zpowers x
abbrev N (x : G) := normalizer (C x : Set G)
/-- Normalizer of the cyclic subgroup, intersected with H. -/
abbrev inN (H : Subgroup G) (x : G) := N x ⊓ H
abbrev two (x y : G) := C x ⊔ C y

lemma gen {x : G} : x ∈ C x := mem_zpowers _

lemma first {x y : G} : x ∈ two x y := mem_sup_left gen

lemma second {x y : G} : y ∈ two x y := mem_sup_right gen

lemma two_le {x y : G} {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) :
    two x y ≤ H :=
  sup_le (zpowers_le.mpr hx) (zpowers_le.mpr hy)

lemma genN {x : G} : x ∈ N x := le_normalizer gen

lemma genInN {x : G} {H : Subgroup G} (hx : x ∈ H) : x ∈ inN H x :=
  ⟨genN, hx⟩

lemma cardC (x : G) : Nat.card (C x) = orderOf x := Nat.card_zpowers _

lemma card_ind {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  simpa only [relIndex_bot_left] using relIndex_mul_relIndex ⊥ H K bot_le h

lemma card_restrict {H K : Subgroup G} (h : H ≤ K) : Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (subgroupOfEquivOfLe h).toEquiv

lemma norm_restrict {H K : Subgroup G} (h : H ≤ K) :
    normalizer (H.subgroupOf K : Set K) = (normalizer (H : Set G) ⊓ K).subgroupOf K := by
  rw [inf_subgroupOf_right]
  ext g
  change g ∈ normalizer (H.subgroupOf K : Set K) ↔ (g : G) ∈ normalizer (H : Set G)
  rw [mem_normalizer_iff, mem_normalizer_iff]
  constructor
  · intro hg x
    constructor
    · intro hx
      exact (hg ⟨x, h hx⟩).mp hx
    · intro hx
      have hxK : x ∈ K := by
        simpa [mul_assoc] using K.mul_mem (K.inv_mem g.2) (K.mul_mem (h hx) g.2)
      exact (hg ⟨x, hxK⟩).mpr hx
  · intro hg x
    exact hg x

lemma factor_sup {H K : Subgroup G} (hn : K ≤ normalizer (H : Set G)) {x : G}
    (hx : x ∈ H ⊔ K) : ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  change x ∈ (↑(H ⊔ K) : Set G) at hx
  rw [coe_mul_of_right_le_normalizer_left _ _ hn] at hx
  exact hx

variable [Finite G]

lemma norm_congruence {p : ℕ} [Fact p.Prime] {x : G} (ho : orderOf x = p)
    {H : Subgroup G} (hx : x ∈ H) :
    Nat.card (inN H x) % (p * p) = Nat.card H % (p * p) := by
  have hc : Nat.card ((C x).subgroupOf H) = p ^ 1 := by
    rw [card_restrict (zpowers_le.mpr hx), cardC, ho, pow_one]
  have hm := Sylow.card_normalizer_modEq_card hc
  rw [norm_restrict (zpowers_le.mpr hx), card_restrict inf_le_right, pow_two] at hm
  exact hm

lemma norm_dvd {x : G} {p : ℕ} (hp : p.Prime) (ho : orderOf x = p) :
    Nat.card (N x) ∣ Nat.card (centralizer ({x} : Set G)) * (p - 1) := by
  have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective (C x).normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex, IsCyclic.card_mulAut,
    cardC, ho, Nat.totient_prime hp] at h
  have he : centralizer (C x : Set G) = centralizer ({x} : Set G) := by
    rw [C, zpowers_eq_closure, centralizer_closure]
  rw [← he, ← card_ind (centralizer_le_normalizer (C x : Set G))]
  exact Nat.mul_dvd_mul_left _ h

lemma normalized {x y : G} (k : ℕ) (h : y * x * y⁻¹ = x ^ k) : y ∈ N x := by
  rw [N, mem_normalizer_iff_map_conj_eq]
  apply eq_of_le_of_card_ge
  · rw [C, MonoidHom.map_zpowers, zpowers_le]
    change y * x * y⁻¹ ∈ C x
    rw [h]
    exact (C x).pow_mem gen _
  · rw [card_map_of_injective (MulAut.conj y).injective]

lemma short_power {x y : G} {n : ℕ} (ho : orderOf x = n) (hy : y ∈ C x) :
    ∃ i : Fin n, x ^ i.val = y := by
  classical
  obtain ⟨k, hk, e⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
  exact ⟨⟨k, ho ▸ Finset.mem_range.mp hk⟩, e⟩

lemma card_le_product {H K U : Subgroup G} (hd : Disjoint H K)
    (hH : H ≤ U) (hK : K ≤ U) : Nat.card H * Nat.card K ≤ Nat.card U := by
  have h := relIndex_le_of_le_right (H := H) hK (H.subgroupOf U).index_ne_zero_of_finite
  rw [← inf_relIndex_right H K, disjoint_iff.mp hd, relIndex_bot_left] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (card_ind hH)

lemma card_sup {H K : Subgroup G} (hn : K ≤ normalizer (H : Set G)) (hd : Disjoint H K) :
    Nat.card (H ⊔ K : Subgroup G) = Nat.card H * Nat.card K := by
  apply le_antisymm _ (card_le_product hd le_sup_left le_sup_right)
  let f : H × K → ↥(H ⊔ K : Subgroup G) :=
    fun z => ⟨z.1.1 * z.2.1, mul_mem (mem_sup_left z.1.2) (mem_sup_right z.2.2)⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := factor_sup hn hx
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

lemma card_two {x y : G} (hn : y ∈ N x) (hc : (orderOf x).Coprime (orderOf y)) :
    Nat.card (two x y) = orderOf x * orderOf y := by
  have hd : Disjoint (C x) (C y) := disjoint_of_coprime_natCard (by rwa [cardC, cardC])
  rw [two, card_sup (zpowers_le.mpr hn) hd, cardC, cardC]

lemma prime_disjoint {x : G} (hp : (orderOf x).Prime) {H : Subgroup G} (hx : x ∉ H) :
    Disjoint (C x) H := by
  rw [disjoint_iff, ← Subgroup.card_eq_one]
  have hd := card_dvd_of_le (show C x ⊓ H ≤ C x from inf_le_left)
  rw [cardC] at hd
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact h
  have he : C x ⊓ H = C x :=
    eq_of_le_of_card_ge inf_le_left (by rw [h, cardC])
  exact (hx ((inf_eq_left.mp he) gen)).elim

lemma prime_element {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (h : p ∣ Nat.card H) : ∃ x ∈ H, orderOf x = p := by
  obtain ⟨⟨x, hx⟩, hxo⟩ := exists_prime_orderOf_dvd_card' p h
  exact ⟨x, hx, (Subgroup.orderOf_mk x hx).symm.trans hxo⟩

end Groups

/-! ## Prime degree actions and transfer -/

section Actions

variable {p : ℕ} [Fact p.Prime] {s : Sym p} {H : Groups p}

lemma fullCycle (ho : orderOf s = p) : s.IsCycle :=
  Perm.isCycle_of_prime_order'' (by rw [Fintype.card_fin]; exact Fact.out)
    (by rw [Fintype.card_fin, ho])

lemma transitive (ho : orderOf s = p) (hs : s ∈ H) : TransitiveSubgroup p H := by
  have h := fullCycle ho
  have hm (x : Fin p) : s x ≠ x := by
    have hcard : s.support = Finset.univ :=
      Finset.eq_univ_of_card s.support (by rw [← h.orderOf, ho, Fintype.card_fin])
    exact Perm.mem_support.mp (hcard.symm ▸ Finset.mem_univ x)
  intro x y
  obtain ⟨i, he⟩ := h.exists_zpow_eq (hm x) (hm y)
  exact ⟨s ^ i, H.zpow_mem hs i, he⟩

lemma primitive (ho : orderOf s = p) (hs : s ∈ H) : IsPreprimitive H (Fin p) := by
  have : IsPretransitive H (Fin p) := by
    constructor
    intro x y
    obtain ⟨g, hg, e⟩ := transitive ho hs x y
    exact ⟨⟨g, hg⟩, e⟩
  exact IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; exact Fact.out)

/-- A self-normalizing subgroup of prime order gives a normal complement.
Primitivity forces this complement to be trivial. -/
lemma small_normalizer (ho : orderOf s = p) (hs : s ∈ H) (hc : Nat.card (inN H s) = p) :
    H = C s := by
  let P := (C s).subgroupOf H
  have hle : C s ≤ H := zpowers_le.mpr hs
  have hP : Nat.card P = p := (card_restrict hle).trans ((cardC s).trans ho)
  have hn : Nat.card (normalizer (P : Set H)) = p := by
    unfold P
    rw [norm_restrict hle, card_restrict inf_le_right]
    exact hc
  have hnP : normalizer (P : Set H) = P :=
    (eq_of_le_of_card_ge le_normalizer (by rw [hn, hP])).symm
  have hp : p.Prime := Fact.out
  have hP' : Nat.card P = p ^ 1 := by rw [hP, pow_one]
  have hi : ¬p ∣ P.index := by
    intro hd
    have hh : p ^ (1 + 1) ∣ Nat.card H := by
      rw [pow_two, ← P.card_mul_index, hP]
      exact Nat.mul_dvd_mul_left _ hd
    have hd' := Sylow.prime_pow_dvd_card_normalizer hh hP'
    rw [hn, pow_two] at hd'
    have : p * p ≤ p := Nat.le_of_dvd hp.pos hd'
    nlinarith [hp.one_lt]
  let S : Sylow p H := (IsPGroup.of_card hP').toSylow hi
  have hZ : normalizer (S : Set H) ≤ centralizer (S : Set H) := by
    change normalizer (P : Set H) ≤ centralizer (P : Set H)
    rw [hnP]
    have : IsCyclic P := isCyclic_of_prime_card hP
    exact P.le_centralizer
  let K := (MonoidHom.transferSylow S hZ).ker
  have hK : K = ⊥ := by
    have : IsPreprimitive H (Fin p) := primitive ho hs
    by_cases hfix : fixedPoints K (Fin p) = Set.univ
    · apply K.eq_bot_iff_forall.mpr
      intro g hg
      apply Subtype.ext
      apply Perm.ext
      intro i
      have hi' : i ∈ fixedPoints K (Fin p) := hfix.symm ▸ Set.mem_univ i
      exact hi' ⟨g, hg⟩
    have : IsPretransitive K (Fin p) := IsQuasiPreprimitive.isPretransitive_of_normal hfix
    let x : Fin p := ⟨0, hp.pos⟩
    have hd := (stabilizer K x).index_dvd_card
    rw [index_stabilizer_of_transitive, Nat.card_fin] at hd
    exact (MonoidHom.not_dvd_card_ker_transferSylow S hZ hd).elim
  have hcp : Nat.card K * Nat.card P = Nat.card H :=
    (MonoidHom.ker_transferSylow_isComplement' S hZ).card_mul_card
  rw [hK, card_bot, one_mul, hP] at hcp
  exact (eq_of_le_of_card_ge hle (by rw [cardC, ho, ← hcp])).symm

lemma prime_congruence (hd : p ∣ Nat.card H) (hc : Nat.card H % (p*p) = p) :
    Nat.card H = p := by
  obtain ⟨x,hx,ho⟩ := prime_element hd
  have hz : Nat.card (centralizer ({x} : Set (Sym p))) = p := by
    have cyc := fullCycle ho
    rw [Perm.nat_card_centralizer,cyc.cycleType,← cyc.orderOf,ho,Fintype.card_fin]
    simp
  have hm := norm_dvd Fact.out ho
  rw [hz] at hm
  have ht : p.Prime := Fact.out
  have hle : Nat.card (inN H x) < p*p := by
    have h₁ := Nat.le_of_dvd (Nat.mul_pos ht.pos (Nat.sub_pos_of_lt ht.one_lt)) hm
    exact lt_of_le_of_lt ((Nat.le_of_dvd Nat.card_pos (card_dvd_of_le (show inN H x ≤ N x from inf_le_left))).trans h₁)
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt ht.pos (by decide : 0 < 1)) ht.pos)
  have hN := norm_congruence ho hx
  rw [Nat.mod_eq_of_lt hle,hc] at hN
  rw [small_normalizer ho hx hN,cardC,ho]

end Actions

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

lemma no56 (H : Groups 7) : Nat.card H ≠ 56 := by
  intro hc
  have hh := prime_congruence (H := H) (p := 7) (by rw [hc]; decide) (by rw [hc])
  omega

/-- Restrict a pointwise stabilizer to the complement of its fixed set. -/
lemma fixing_image {n m : ℕ} (H : Groups n) (s : Set (Fin n))
    (hc : Nat.card (SubMulAction.ofFixingSubgroup H s) = m) :
    ∃ K : Groups m, Nat.card K = Nat.card (fixingSubgroup H s) := by
  let X := SubMulAction.ofFixingSubgroup H s
  let U := fixingSubgroup H s
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card X = Nat.card (Fin m) by rw [hc, Nat.card_fin])
  let f : U →* Sym m := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom U X)
  have hf : Function.Injective f := by
    intro g k he
    have he' : MulAction.toPermHom U X g = MulAction.toPermHom U X k :=
      e.permCongrHom.injective he
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro x
    by_cases hx : x ∈ s
    · exact ((mem_fixingSubgroup_iff H).mp g.property x hx).trans
        ((mem_fixingSubgroup_iff H).mp k.property x hx).symm
    · let y : X := ⟨x, hx⟩
      exact congrArg (fun u : Perm X => (u y).val) he'
  exact ⟨f.range, (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm⟩

/-- A seven-cycle in a primitive group of degree twelve forces
six-transitivity. Fixing five points leaves an action on seven. -/
lemma seven_divides {H : GP} (hp : IsPreprimitive H X) (hd : 7 ∣ Nat.card H) :
    95040 ∣ Nat.card H ∧ Nat.card H ≠ 5322240 := by
  obtain ⟨g, hg, hg7⟩ := prime_element hd
  have hcy : g.IsCycle := Perm.isCycle_of_prime_order' (by rw [hg7]; exact Nat.prime_seven)
    (by rw [Fintype.card_fin, hg7]; decide)
  let S := (g.support : Set (Fin 12))ᶜ
  have hs : S.ncard = 5 := by
    have hc := Set.ncard_add_ncard_compl (s := (g.support : Set (Fin 12)))
    rw [Set.ncard_coe_finset, ← hcy.orderOf, hg7, Nat.card_fin] at hc
    unfold S
    omega
  have hX : Nat.card (SubMulAction.ofFixingSubgroup H S) = 7 := by
    change Nat.card (Sᶜ : Set (Fin 12)) = 7
    rw [Nat.card_coe_set_eq, show Sᶜ = (g.support : Set (Fin 12)) by simp [S],
      Set.ncard_coe_finset, ← hcy.orderOf, hg7]
  have h5 : IsMultiplyPreprimitive H (Fin 12) 6 := by
    have : IsPretransitive (fixingSubgroup H S) (SubMulAction.ofFixingSubgroup H S) :=
      Perm.isPretransitive_of_isCycle_mem hcy hg
    apply hp.isMultiplyPreprimitive (n := 4) hs
    · rw [Nat.card_fin]; decide
    · exact IsPreprimitive.of_prime_card (by rw [hX]; exact Nat.prime_seven)
  have h4 : IsMultiplyPretransitive H (Fin 12) 5 :=
    isMultiplyPretransitive_of_le (n := 6) (by decide) (by rw [Nat.card_fin]; decide)
  have hi := h4.index_of_fixingSubgroup_mul hs
  rw [Nat.card_fin, show Nat.factorial (12 - 5) = 5040 by decide,
    show Nat.factorial 12 = 479001600 by decide] at hi
  have hi' : (fixingSubgroup H S).index = 95040 := by omega
  have hm := (fixingSubgroup H S).index_mul_card
  rw [hi'] at hm
  refine ⟨⟨_, hm.symm⟩, fun h => ?_⟩
  obtain ⟨K, hK⟩ := fixing_image H S hX
  rw [h, show 5322240 = 95040 * 56 by decide] at hm
  exact no56 K (hK.trans (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 95040) hm))

-- Arithmetic sieve for the order of the even point stabilizer.
set_option maxHeartbeats 800000 in
lemma prime_exponents : ∀ i : Fin 8, ∀ j : Fin 5, ∀ k : Fin 2,
      let t := 2 ^ i.val * 3 ^ j.val * 7 ^ k.val
      t ≠ 1 → 55 * t % 121 = 55 % 121 →
      (55 * t % 25 = 5 ∨ 55 * t % 25 = 10 ∨ 55 * t % 25 = 20) →
      (7 ∣ 55 * t → 7920 ∣ 55 * t ∧ 55 * t ≠ 443520) →
      55 * t = 660 ∨ 55 * t = 7920 := by decide +kernel

lemma factor11 (n : ℕ) (hd : 55 * n ∣ 19958400) (h5 : ¬5 ∣ n) :
    ∃ i : Fin 8, ∃ j : Fin 5, ∃ k : Fin 2, n = 2 ^ i.val * 3 ^ j.val * 7 ^ k.val := by
  rw [show 19958400 = 55 * (2 ^ 7 * 3 ^ 4 * (5 * 7)) by decide] at hd
  have hn : n ∣ 2 ^ 7 * 3 ^ 4 * (5 * 7) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 55) hd
  have hn' : n ∣ 2 ^ 7 * 3 ^ 4 * 7 := by
    apply (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_right
    rwa [show 2 ^ 7 * 3 ^ 4 * 7 * 5 = 2 ^ 7 * 3 ^ 4 * (5 * 7) by decide]
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hn'
  obtain ⟨u, w, hu, hw, huw⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨i, hi, hiu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j, hj, hjw⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hw
  obtain ⟨k, hk, hky⟩ := (Nat.dvd_prime_pow Nat.prime_seven (m := 1) (i := y)).mp hy
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, ⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  dsimp only
  rw [hxy, huw, hiu, hjw, hky]

lemma normal_sizes11 (m : ℕ) (ha : 5 ∣ m) (hb : m ∣ 100) (hl : 5 * m ≤ 100) :
    m = 5 ∨ m = 10 ∨ m = 20 := by
  have h := Nat.pos_of_dvd_of_pos hb (by decide)
  have hm15 : m ≠ 15 := fun h => absurd (h ▸ hb : 15 ∣ 100) (by decide)
  omega

lemma arithmetic11 (n m : ℕ) (hne : n ≠ 1)
    (hd : 55 * n ∣ 19958400) (hc : 55 * n % 121 = 55 % 121)
    (hm : m % 25 = 55 * n % 25) (ha : 5 ∣ m) (hb : m ∣ 100) (hl : 5 * m ≤ 100)
    (h7 : 7 ∣ 55 * n → 7920 ∣ 55 * n ∧ 55 * n ≠ 443520) :
    (55 * n = 660 ∧ m = 10) ∨ (55 * n = 7920 ∧ m = 20) := by
  have h₁ := normal_sizes11 m ha hb hl
  have hrem : 55 * n % 25 = 5 ∨ 55 * n % 25 = 10 ∨ 55 * n % 25 = 20 := by
    rw [← hm]
    rcases h₁ with h | h | h <;> rw [h] <;> decide
  have h5 : ¬5 ∣ n := by
    intro h
    have h' : 25 ∣ 55 * n := Nat.mul_dvd_mul (by decide : 5 ∣ 55) h
    rw [Nat.mod_eq_zero_of_dvd h'] at hrem
    exact (by decide : ¬(0 = 5 ∨ 0 = 10 ∨ 0 = 20)) hrem
  obtain ⟨i, j, k, hk⟩ := factor11 n hd h5
  have h := prime_exponents i j k
  dsimp only at h
  rw [← hk] at h
  have hf := h hne hc hrem h7
  clear h hc hd hrem h5 ha hb hl hk hne h7
  rcases hf with hf | hf
  · left
    rw [hf] at hm
    exact ⟨hf, by omega⟩
  · right
    rw [hf] at hm
    exact ⟨hf, by omega⟩

/-! ## The eleven-cycle and the paired five-cycles -/

abbrev A := alternatingGroup X

/-- Small permutations specified by their forward and inverse tables. -/
def table {n : ℕ} (f g : Fin n → Fin n) (hl : ∀ i, g (f i) = i)
    (hr : ∀ i, f (g i) = i) : Sym n := ⟨f, g, hl, hr⟩

def s : P :=
  table ![0,2,3,4,5,6,7,8,9,10,11,1] ![0,11,1,2,3,4,5,6,7,8,9,10] (by decide) (by decide)

def r : P :=
  table ![0,1,5,9,2,6,10,3,7,11,4,8] ![0,1,4,7,10,2,5,8,11,3,6,9] (by decide) (by decide)

def v : P :=
  table ![0,1,11,10,9,8,7,6,5,4,3,2] ![0,1,11,10,9,8,7,6,5,4,3,2] (by decide) (by decide)

def e : P :=
  table ![0,1,2,9,4,5,6,3,7,11,10,8] ![0,1,2,7,4,5,6,8,11,3,10,9] (by decide) (by decide)

def y : P :=
  table ![0,1,2,11,10,6,4,3,8,7,5,9] ![0,1,2,7,6,10,5,9,8,11,4,3] (by decide) (by decide)

def w : P :=
  table ![1,0,11,10,9,8,7,6,5,4,3,2] ![1,0,11,10,9,8,7,6,5,4,3,2] (by decide) (by decide)

lemma so : orderOf s = 11 := orderOf_eq_prime (by decide) (by decide)
lemma ro : orderOf r = 5 := orderOf_eq_prime (by decide) (by decide)
lemma eo : orderOf e = 5 := orderOf_eq_prime (by decide) (by decide)
lemma yo : orderOf y = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

lemma se : s ∈ A := Perm.mem_alternatingGroup.mpr (by decide)
lemma re : r ∈ A := Perm.mem_alternatingGroup.mpr (by decide)
lemma ee : e ∈ A := Perm.mem_alternatingGroup.mpr (by decide)
lemma ye : y ∈ A := Perm.mem_alternatingGroup.mpr (by decide)
lemma we : w ∈ A := Perm.mem_alternatingGroup.mpr (by decide)
lemma vo : v ∉ A := by rw [Perm.mem_alternatingGroup]; decide

lemma s0 : s (0 : X) = 0 := by decide
lemma r0 : r (0 : X) = 0 := by decide
lemma v0 : v (0 : X) = 0 := by decide
lemma rns : r ∈ N s := normalized 4 (by decide)
lemma vns : v ∈ N s := normalized 10 (by decide)
lemma vnr : v ∈ N r := normalized 1 (by decide)
lemma enr : e ∈ N r := normalized 1 (by decide)
lemma ynr : y ∈ N r := normalized 2 (by decide)
lemma yne : y ∈ N e := normalized 2 (by decide)
lemma wnr : w ∈ N r := normalized 1 (by decide)

lemma s_cycle {p : P} (h : orderOf p = 11) : p.IsCycle :=
  Perm.isCycle_of_prime_order' (by rw [h]; decide) (by rw [Fintype.card_fin,h]; decide)

lemma sMoves (x : X) (h : x ≠ 0) : s x ≠ x := by
  revert x
  decide

lemma s_orbit {x z : X} (hx : x ≠ 0) (hz : z ≠ 0) : ∃ a ∈ C s, a x = z := by
  obtain ⟨i,hi⟩ := (s_cycle so).exists_zpow_eq (sMoves x hx) (sMoves z hz)
  exact ⟨s ^ i, (C s).zpow_mem gen i, hi⟩

end Twelve.Prim

namespace Twelve.Prim

open Equiv MulAction Subgroup OMA.S_oeis_a002106
open scoped Pointwise

/-! ## The order of a point stabilizer

A stabilizer of order eleven would give a sharply doubly transitive action.
In that case all but one of the permutations carrying zero to a prescribed
different point have a fixed point. But there are both an involution and
a permutation of order three without fixed points in a suitable transporter.
-/

variable {H : GP}

lemma base_card (H : GP) (x : X) :
    Nat.card (H ⊓ stabilizer P x : GP) = Nat.card (stabilizer H x) := by
  have he : (H ⊓ stabilizer P x : GP).subgroupOf H = stabilizer H x := by
    rw [inf_subgroupOf_left]
    ext p
    rfl
  rw [← he,card_restrict inf_le_left]

lemma base_size (ht : TransitiveSubgroup 12 H) : Nat.card H = 12 * Nat.card (baseGroup H) := by
  have : IsPretransitive H X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p,hp,he⟩ := ht x y
    exact ⟨⟨p,hp⟩,he⟩
  have he := (stabilizer H (0 : X)).index_mul_card
  rw [index_stabilizer_of_transitive,Nat.card_fin] at he
  rw [baseGroup,base_card]
  exact he.symm

lemma base_image (H : GP) : ∃ K : Groups 11, Nat.card K = Nat.card (baseGroup H) := by
  have hc : Nat.card (SubMulAction.ofFixingSubgroup H ({0} : Set X)) = 11 := by
    change Nat.card (({0} : Set X)ᶜ : Set X) = 11
    rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,Nat.card_fin]
  have he : fixingSubgroup H ({0} : Set X) = stabilizer H (0 : X) := by
    ext p
    simp [mem_fixingSubgroup_iff,mem_stabilizer_iff]
  rw [baseGroup,base_card,← he]
  exact fixing_image H _ hc

lemma s_in_base (hs : s ∈ H) : s ∈ baseGroup H := ⟨hs,s0⟩

lemma base_moves (hs : s ∈ H) {x z : X} (hx : x ≠ 0) (hz : z ≠ 0) :
    ∃ p ∈ baseGroup H, p x = z := by
  obtain ⟨p,hp,he⟩ := s_orbit hx hz
  exact ⟨p,zpowers_le.mpr (s_in_base hs) hp,he⟩

lemma prim (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) : IsPreprimitive H X := by
  have : IsPretransitive H X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p,hp,he⟩ := ht x y
    exact ⟨⟨p,hp⟩,he⟩
  apply IsPreprimitive.of_isTrivialBlock_base (0 : X)
  intro B h0 hB
  by_cases h : ∃ x ∈ B, x ≠ 0
  · obtain ⟨x,hx,hx0⟩ := h
    right
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = 0
    · rwa [hz]
    obtain ⟨p,hp,rfl⟩ := base_moves hs hx0 hz
    obtain ⟨hp,hf⟩ := mem_base.mp hp
    have hP : (⟨p,hp⟩ : H) ∈ stabilizer H B :=
      hB.stabilizer_le h0 (show (⟨p,hp⟩ : H) ∈ stabilizer H (0 : X) from hf)
    have hPB := mem_stabilizer_iff.mp hP
    exact hPB ▸ (show p x ∈ (⟨p,hp⟩ : H) • B from ⟨x,hx,rfl⟩)
  · left
    push Not at h
    exact fun x hx y hy => (h x hx).trans (h y hy).symm

lemma even_transitive (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) :
    TransitiveSubgroup 12 (A ⊓ H) := by
  obtain ⟨g,hg,hg0⟩ := ht 0 1
  let p := g⁻¹ * s * g
  have hpH : p ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hg) hs) hg
  have hpA : p ∈ A := by
    rw [Perm.mem_alternatingGroup]
    simp only [p,map_mul,Perm.mem_alternatingGroup.mp se,mul_one,map_inv,inv_mul_cancel]
  have hp : p 0 ≠ 0 := by
    intro e
    have he := congrArg g e
    simp [p,Perm.mul_apply,hg0] at he
    exact sMoves 1 (by decide) he
  have reach (x : X) : ∃ u ∈ (A ⊓ H : GP), u 0 = x := by
    by_cases hx : x = 0
    · exact ⟨1,one_mem _,hx.symm⟩
    obtain ⟨q,hq,he⟩ := base_moves (H := A ⊓ H) ⟨se,hs⟩ hp hx
    exact ⟨q*p,mul_mem (mem_base.mp hq).1 ⟨hpA,hpH⟩,he⟩
  intro x y
  obtain ⟨p,hp,rfl⟩ := reach x
  obtain ⟨q,hq,rfl⟩ := reach y
  exact ⟨q*p⁻¹,mul_mem hq (inv_mem hp),by simp⟩

lemma trivial_two (hs : s ∈ H) (hc : Nat.card (baseGroup H) = 11)
    {g : P} (hg : g ∈ H) {x y : X} (hne : x ≠ y) (hx : g x = x) (hy : g y = y)
    (ht : TransitiveSubgroup 12 H) : g = 1 := by
  obtain ⟨p,hp,hpx⟩ := ht x 0
  have hq : p*g*p⁻¹ ∈ baseGroup H := by
    refine ⟨H.mul_mem (H.mul_mem hp hg) (H.inv_mem hp),?_⟩
    change (p*g*p⁻¹) 0 = 0
    rw [← hpx]
    simp [Perm.mul_apply,hx]
  have he : C s = baseGroup H :=
    eq_of_le_of_card_ge (zpowers_le.mpr (s_in_base hs)) (by rw [hc,cardC,so])
  by_contra hh
  have hq' : p*g*p⁻¹ ≠ 1 := by
    intro h
    exact hh (by simpa [mul_assoc] using congrArg (fun a => p⁻¹ * a * p) h)
  have hsub : C (p*g*p⁻¹) ≤ baseGroup H := zpowers_le.mpr hq
  have hd := card_dvd_of_le hsub
  rw [hc] at hd
  have hsz := ((Nat.dvd_prime Nat.prime_eleven).mp hd).resolve_left
    (fun h => hq' (Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp h) ▸
      (gen : p*g*p⁻¹ ∈ C (p*g*p⁻¹)))))
  have hfull := eq_of_le_of_card_ge hsub (by rw [hc,hsz])
  have hf : C (p*g*p⁻¹) ≤ stabilizer P (p y) := by
    rw [zpowers_le]
    change (p*g*p⁻¹) (p y) = p y
    simp [Perm.mul_apply,hy]
  rw [hfull] at hf
  exact sMoves (p y) (fun e => hne (p.injective (hpx.trans e.symm))) (hf (s_in_base hs))

lemma order_fixed {g : P} (hg : g ∈ H) (ht : TransitiveSubgroup 12 H) {x : X}
    (hx : g x = x) : orderOf g ∣ Nat.card (baseGroup H) := by
  obtain ⟨p,hp,hpx⟩ := ht x 0
  have hq : MulAut.conj p g ∈ baseGroup H := by
    refine ⟨H.mul_mem (H.mul_mem hp hg) (H.inv_mem hp),?_⟩
    change (p*g*p⁻¹) 0 = 0
    rw [← hpx]
    simp [Perm.mul_apply,hx]
  have hd := card_dvd_of_le (zpowers_le.mpr hq)
  rw [Nat.card_zpowers,(MulAut.conj p).orderOf_eq] at hd
  exact hd

lemma not_thin (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) :
    Nat.card (baseGroup H) ≠ 11 := by
  classical
  intro hc
  have h3 : 3 ∣ Nat.card H := by rw [base_size ht,hc]; decide
  obtain ⟨g,hg,ho⟩ := prime_element h3
  have hfree : ∀ x, g x ≠ x := by
    intro x h
    have hd := order_fixed hg ht h
    rw [ho,hc] at hd
    exact absurd hd (by decide)
  let y := g 0
  have hy : y ≠ 0 := hfree _
  have hz : g⁻¹ 0 ≠ 0 := by
    intro h
    have he := congrArg g h
    exact hy (by simpa [y] using he.symm)
  obtain ⟨k,hk,he⟩ := base_moves hs hy hz
  have k0 := (mem_base.mp hk).2
  have hkg : g*k ∈ H := mul_mem hg (mem_base.mp hk).1
  have k₁ : (g*k) 0 = y := by rw [Perm.mul_apply,k0]
  have k₂ : (g*k) y = 0 := by simp [Perm.mul_apply,he]
  have h2 : orderOf (g*k) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [pow_two]
      exact trivial_two hs hc (H.mul_mem hkg hkg) hy
        (by rw [Perm.mul_apply,k₂,k₁]) (by rw [Perm.mul_apply,k₁,k₂]) ht
    · exact fun e => hy (k₁.symm.trans (by rw [e]; rfl))
  have hk1 : (⟨k,hk⟩ : baseGroup H) ≠ 1 := by
    intro eq
    have : k = 1 := congrArg Subtype.val eq
    rw [this,mul_one,ho] at h2
    contradiction
  let D := (Finset.univ.erase (0 : X)).erase y
  have hD (z : X) (h : z ∈ D) : ∃ a : baseGroup H, (g*a.val) z = z := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp h
    have h₀ := (Finset.mem_erase.mp h).1
    have hn : g⁻¹ z ≠ 0 := by
      intro eq
      have heq := congrArg g eq
      exact hne (by simpa [y] using heq)
    obtain ⟨a,ha,ea⟩ := base_moves hs h₀ hn
    exact ⟨⟨a,ha⟩,by change (g*a) z = z; simp [Perm.mul_apply,ea]⟩
  choose f hf using hD
  let D' := (Finset.univ.erase (1 : baseGroup H)).erase ⟨k,hk⟩
  have lim : D.card ≤ D'.card := by
    refine Finset.card_le_card_of_injOn (fun z => if h : z ∈ D then f z h else 1) ?_ ?_
    · intro z h
      simp only [dif_pos (show z ∈ D from h)]
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
      · intro e
        have hz' := hf z h
        rw [e] at hz'
        have hd := order_fixed hkg ht hz'
        rw [h2,hc] at hd
        exact absurd hd (by decide)
      · intro e
        have hz' := hf z h
        rw [e] at hz'
        exact hfree z (by simpa using hz')
    · intro x hx z hz he
      simp only [dif_pos (show x ∈ D from hx), dif_pos (show z ∈ D from hz)] at he
      by_contra ne
      have h₀ := hf z hz
      rw [← he] at h₀
      have h₁ := hf x hx
      have hmem : g*(f x hx).val ∈ H := mul_mem hg (mem_base.mp (f x hx).property).1
      have eq := trivial_two hs hc hmem ne h₁ h₀ ht
      have hh := congrArg (fun a : P => a 0) eq
      have hx0 := (mem_base.mp (f x hx).property).2
      exact hy (by simpa [Perm.mul_apply,hx0,y] using hh)
  have cD : D.card = 10 := by
    simp [D, Finset.card_erase_of_mem, hy]
  have cD' : D'.card = 9 := by
    rw [Nat.card_eq_fintype_card] at hc
    simp [D',Finset.card_erase_of_mem,hk1,hc]
  omega

end Twelve.Prim

namespace Twelve.Prim

open Equiv Subgroup MulAction OMA.S_oeis_a002106

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

variable {H : GP}

lemma double_card (h : ¬ H ≤ A) : Nat.card H = 2 * Nat.card (A ⊓ H : GP) := by
  have hd := A.relIndex_dvd_index_of_normal H
  rw [A, alternatingGroup.index_eq_two] at hd
  have hi : A.relIndex H = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (mt relIndex_eq_one.mp h)
  have hc := card_ind (show A ⊓ H ≤ H from inf_le_right)
  rw [inf_relIndex_right, hi, mul_comm] at hc
  exact hc.symm

lemma over_alt (hle : A ≤ H) : H = A ∨ H = ⊤ := by
  by_cases h : H ≤ A
  · exact Or.inl (le_antisymm h hle)
  right
  apply eq_top_of_card_eq
  rw [double_card h, inf_of_le_left hle]
  exact two_mul_nat_card_alternatingGroup

lemma bound {x : P} {n : ℕ} (hv : v ∈ N x)
    (h : Nat.card (N x) ≤ 2 * n) : Nat.card (inN A x) ≤ n := by
  rw [double_card (show ¬ N x ≤ A from fun hle => vo (hle hv)), inf_comm] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

lemma s_bound : Nat.card (N s) ≤ 110 := by
  have hc := s_cycle so
  have hz : Nat.card (centralizer ({s} : Set P)) = 11 := by
    rw [Perm.nat_card_centralizer,hc.cycleType,← hc.orderOf,so,Fintype.card_fin]
    simp
  have hb := norm_dvd Nat.prime_eleven so
  rw [hz] at hb
  exact Nat.le_of_dvd (by decide) hb

lemma Bsize : Nat.card (two s r) = 55 := by
  rw [card_two rns (by rw [so,ro]; decide),so,ro]

lemma s_norm : inN A s = two s r :=
  (eq_of_le_of_card_ge (two_le (genInN se) ⟨rns,re⟩)
    ((bound (n := 55) vns s_bound).trans_eq Bsize.symm)).symm

lemma rotate (ha : H ≤ A) (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) :
    r ∈ H ∧ Nat.card (baseGroup H) % 121 = 55 := by
  let K := baseGroup H
  have hK := s_in_base hs
  have hl : inN K s ≤ two s r := by
    rw [← s_norm]
    exact inf_le_inf_left _ (le_trans inf_le_left ha)
  have hd := card_dvd_of_le hl
  rw [Bsize] at hd
  have h1 := card_dvd_of_le (zpowers_le.mpr (genInN hK))
  rw [Nat.card_zpowers,so] at h1
  have hc : Nat.card (inN K s) % 121 = Nat.card K % 121 := norm_congruence so hK
  obtain ⟨i,hi⟩ := h1
  rw [hi,show 55 = 11 * 5 by decide] at hd
  rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 11) hd)
    with h | h
  · rw [h,mul_one] at hi
    rw [hi] at hc
    obtain ⟨L,hL⟩ := base_image H
    have hx := card_dvd_of_le (zpowers_le.mpr hK)
    rw [Nat.card_zpowers,so] at hx
    have hu := prime_congruence (H := L) (p := 11) (by rwa [hL]) (by rw [hL]; exact hc.symm)
    exact (not_thin hs ht (hL.symm.trans hu)).elim
  · rw [h] at hi
    have he := eq_of_le_of_card_ge hl (by rw [Bsize,hi])
    have hr : r ∈ inN K s := by rw [he]; exact second
    exact ⟨hr.2.1,hc.symm.trans (by rw [hi])⟩

lemma excludes (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) (hr : r ∈ H)
    (hn : ¬ A ≤ H) : e ∉ H := by
  intro he
  have hw : (e⁻¹ * s⁻¹ * e * s * r) ^ 2 ∈ H :=
    H.pow_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem he)
      (H.inv_mem hs)) he) hs) hr) _
  have hc : ((e⁻¹ * s⁻¹ * e * s * r) ^ 2).support.card = 3 := by decide +kernel
  exact hn (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (prim hs ht) (card_support_eq_three_iff.mp hc) hw)

/-- The even normalizer of the pair of five-cycles and its zero stabilizer. -/
abbrev U := inN A r
abbrev T := inN (baseGroup A) r

lemma r_bound : Nat.card U ≤ 200 := by
  apply bound vnr
  have hc : Nat.card (centralizer ({r} : Set P)) = 100 := by
    obtain ⟨k,hk⟩ := Perm.cycleType_prime_order (σ := r) (by rw [ro]; decide)
    rw [ro] at hk
    have h := r.sum_cycleType
    rw [hk,Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id,
      show r.support.card = 10 by decide] at h
    rw [show k + 1 = 2 by omega, show Multiset.replicate 2 5 = {5,5} by rfl] at hk
    rw [Perm.nat_card_centralizer,hk,Fintype.card_fin]
    simp
  have hd := norm_dvd Nat.prime_five ro
  rw [hc] at hd
  exact Nat.le_of_dvd (by decide) hd

lemma wo : orderOf w = 2 := orderOf_eq_prime (by decide) (by decide)
lemma wU : w ∈ U := ⟨wnr,we⟩
lemma wT : w ∉ T := fun h => (by decide : w 0 ≠ 0) h.2.2
lemma eT : e ∈ T := ⟨enr,ee,show e 0 = 0 by decide⟩
lemma tU : T ≤ U := inf_le_inf_left _ inf_le_left

lemma t_upper : Nat.card T ≤ 100 ∧ 2 * Nat.card T ≤ Nat.card U := by
  have hp := card_le_product (prime_disjoint (by rw [wo]; decide) wT)
    (zpowers_le.mpr wU) tU
  rw [cardC,wo] at hp
  have hb := r_bound
  exact ⟨Nat.le_of_mul_le_mul_left (hp.trans hb) (by decide : 0 < 2),hp⟩

lemma t_decomp : C r ⊔ two e y = T ∧ Nat.card T = 100 := by
  have hr : r ∈ T := ⟨genN,re,r0⟩
  have hy : y ∈ T := ⟨ynr,ye,show y 0 = 0 by decide⟩
  have hd : Disjoint (C r) (two e y) := by
    apply prime_disjoint (by rw [ro]; decide)
    have h : two e y ≤ stabilizer P (2 : X) :=
      two_le (show e 2 = 2 by decide) (show y 2 = 2 by decide)
    exact fun he => (by decide : r 2 ≠ 2) (h he)
  have hc : Nat.card (C r ⊔ two e y : GP) = 100 := by
    rw [card_sup (two_le enr ynr) hd,cardC,card_two yne (by rw [eo,yo]; decide),ro,eo,yo]
  have he := eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hr) (two_le eT hy))
    (t_upper.1.trans_eq hc.symm)
  exact ⟨he,he ▸ hc⟩

lemma u_size : Nat.card U = 200 := by
  have h := t_upper.2
  rw [t_decomp.2] at h
  exact le_antisymm r_bound h

lemma factor_full {L M F : GP} (hd : Disjoint L M) (hL : L ≤ F) (hM : M ≤ F)
    (hc : Nat.card L * Nat.card M = Nat.card F) {x : P} (hx : x ∈ F) :
    ∃ a ∈ L, ∃ b ∈ M, a * b = x := by
  let f : L × M → F := fun z => ⟨z.1.val*z.2.val,F.mul_mem (hL z.1.2) (hM z.2.2)⟩
  have hi : Function.Injective f := fun _ _ h =>
    mul_injective_of_disjoint hd (congrArg Subtype.val h)
  have hf := ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨hi,(Nat.card_prod L M).trans hc⟩).2
  obtain ⟨⟨a,b⟩,he⟩ := hf ⟨x,hx⟩
  exact ⟨a.val,a.property,b.val,b.property,congrArg Subtype.val he⟩

def f (i : Fin 5) (j : Fin 4) : P := e ^ i.val * y ^ j.val * w

lemma u_form {x : P} (hx : x ∈ U) (hn : x ∉ T) :
    ∃ a ∈ C r, ∃ i : Fin 5, ∃ j : Fin 4, a * f i j = x := by
  obtain ⟨b,hb,c,hc,rfl⟩ := factor_full (prime_disjoint (by rw [wo]; decide) wT).symm
    tU (zpowers_le.mpr wU) (by rw [t_decomp.2,Nat.card_zpowers,wo,u_size]) hx
  obtain ⟨k,rfl⟩ := short_power wo hc
  have hk : k = 1 := by
    by_contra h
    have hz : k.val = 0 := by omega
    rw [hz,pow_zero,mul_one] at hn
    contradiction
  rw [← t_decomp.1] at hb
  obtain ⟨a,ha,d,hd,rfl⟩ := factor_sup (two_le enr ynr) hb
  obtain ⟨u,hu,z,hz,rfl⟩ := factor_sup (zpowers_le.mpr yne) hd
  obtain ⟨i,rfl⟩ := short_power eo hu
  obtain ⟨j,rfl⟩ := short_power yo hz
  exact ⟨a,ha,i,j,by rw [hk,show (1 : Fin 2).val = 1 by rfl,pow_one,f,mul_assoc a]⟩

end Twelve.Prim

namespace Twelve.Prim

open Equiv Subgroup MulAction OMA.S_oeis_a002106

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

variable {H : GP}

lemma norm_sizes {L F : GP} {n : ℕ} (hr : r ∈ L) (hne : e ∉ L)
    (hle : inN L r ≤ F) (he : e ∈ F) (hc : Nat.card F = n) :
    5 ∣ Nat.card (inN L r) ∧ Nat.card (inN L r) ∣ n ∧ 5 * Nat.card (inN L r) ≤ n := by
  have h := card_dvd_of_le (zpowers_le.mpr (genInN hr))
  rw [Nat.card_zpowers,ro] at h
  rw [← hc]
  refine ⟨h,card_dvd_of_le hle,?_⟩
  have hd : Disjoint (C e) (inN L r) :=
    prime_disjoint (by rw [eo]; decide) (fun h => hne h.2)
  have hm := card_le_product hd (zpowers_le.mpr he) hle
  rwa [cardC,eo] at hm

lemma div_seven (hs : s ∈ H) (ht : TransitiveSubgroup 12 H)
    (hd : 7 ∣ Nat.card (baseGroup H)) :
    7920 ∣ Nat.card (baseGroup H) ∧ Nat.card (baseGroup H) ≠ 443520 := by
  have hd' : 7 ∣ Nat.card H := by rw [base_size ht]; exact dvd_mul_of_dvd_right hd _
  obtain ⟨h₁,h₂⟩ := seven_divides (prim hs ht) hd'
  rw [base_size ht,show 95040 = 12 * 7920 by decide] at h₁
  rw [base_size ht] at h₂
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide) h₁,fun h => h₂ (by rw [h])⟩

def Sizes (b k m : ℕ) : Prop :=
    (b = 660 ∧ k = 5 ∧ m = 10) ∨ (b = 7920 ∧ k = 10 ∧ m = 20) ∨
    (b = 95040 ∧ k = 20 ∧ m = 40)

lemma size_arithmetic (b k m : ℕ) (hm : m ∣ 200) (hl : 5 * m ≤ 200)
    (hn : m % 25 = (12 * b) % 25)
    (hc : (b = 55 ∧ k = 5) ∨ (b = 660 ∧ k = 10) ∨ (b = 7920 ∧ k = 20)) :
    Sizes (12 * b) k m := by
  have h35 : m ≠ 35 := fun h => absurd (h ▸ hm : 35 ∣ 200) (by decide)
  have h15 : m ≠ 15 := fun h => absurd (h ▸ hm : 15 ∣ 200) (by decide)
  unfold Sizes
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- Only three orders and three pairs of normalizer orders survive. -/
lemma sizes (ha : H ≤ A) (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) (hr : r ∈ H)
    (hne : e ∉ H) (hc : Nat.card (baseGroup H) % 121 = 55) :
    Sizes (Nat.card H) (Nat.card (inN (baseGroup H) r)) (Nat.card (inN H r)) := by
  have hK : baseGroup H ≤ baseGroup A := inf_le_inf_right _ ha
  have hrK : r ∈ baseGroup H := ⟨hr,r0⟩
  obtain ⟨_,hm,hl⟩ := norm_sizes hr hne (inf_le_inf_left _ ha) (tU eT) u_size
  have hn : Nat.card (inN H r) % 25 = Nat.card H % 25 := norm_congruence ro hr
  rw [base_size ht] at hn ⊢
  apply size_arithmetic _ _ _ hm hl hn
  have hv := card_dvd_of_le (two_le (s_in_base hs) hrK)
  rw [Bsize] at hv
  obtain ⟨n,hb⟩ := hv
  have hd := card_dvd_of_le ha
  rw [base_size ht,hb,A,nat_card_alternatingGroup,Nat.card_fin,
    show Nat.factorial 12 / 2 = 12 * 19958400 by decide] at hd
  have h7 := div_seven hs ht
  have hp : Nat.card (inN (baseGroup H) r) % 25 = Nat.card (baseGroup H) % 25 :=
    norm_congruence ro hrK
  obtain ⟨hx,hy,hz⟩ := norm_sizes hrK (fun h => hne h.1)
    (inf_le_inf_left _ hK) eT t_decomp.2
  rw [hb] at hp h7 hc ⊢
  by_cases he : n = 1
  · left
    rw [he] at hp ⊢
    have ht' := normal_sizes11 _ hx hy hz
    exact ⟨rfl,by omega⟩
  · exact Or.inr (arithmetic11 _ _ he (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)
      hc hp hx hy hz h7)

/-- If an odd permutation occurs, the whole normalizer of the eleven-cycle occurs. -/
lemma has_v (hs : s ∈ H) (ht : TransitiveSubgroup 12 H) (hn : ¬ H ≤ A) :
    v ∈ H := by
  have hc := (rotate (H := A ⊓ H) inf_le_left ⟨se,hs⟩ (even_transitive hs ht)).2
  have hh : Nat.card (inN H s) % 121 = Nat.card H % 121 := norm_congruence so hs
  rw [double_card hn,base_size (even_transitive hs ht)] at hh
  have hl : Nat.card (inN H s) ≤ 110 :=
    (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le (show inN H s ≤ N s from inf_le_left))).trans s_bound
  have he : Nat.card (inN H s) = 110 := by omega
  have hf : inN H s = N s := eq_of_le_of_card_ge inf_le_left (he.symm ▸ s_bound)
  exact (show v ∈ inN H s by rw [hf]; exact vns).2

end Twelve.Prim

namespace Twelve.Prim

open Equiv Subgroup MulAction OMA.S_oeis_a002106
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-! ## The twenty cosets interchanging the two fixed points

Thirteen cases give elements of order seven. The remaining possibilities
generate three groups, up to conjugation by the negation v. The witnesses
below are words in the proposed generators, so no group enumeration is
required for these exclusions.
-/

def witness (i : Fin 5) (j : Fin 4) : P :=
  let x := f i j
  match i.val,j.val with
  | 0,0 => (s*r*x*s*x)^5
  | _,0 => (s*s*x⁻¹*s*x⁻¹)^2
  | 1,1 => (s*x*r)^5
  | 2,1 => (s*x)^5
  | 0,2 => (s*x)^3
  | 2,2 => (s*s*x)^3
  | 4,2 => (s*r*x)^3
  | 2,3 => (s*r⁻¹*x)^5
  | 4,3 => (s*x)^5
  | _,_ => (s*x⁻¹)^3

variable {H : GP} {i : Fin 5} {j : Fin 4}

lemma witness_mem (hs : s ∈ H) (hr : r ∈ H) (hx : f i j ∈ H) : witness i j ∈ H := by
  have hxi := H.inv_mem hx
  have hri := H.inv_mem hr
  unfold witness
  dsimp only
  split <;> repeat' first | assumption | apply H.pow_mem | apply H.mul_mem

set_option maxHeartbeats 5000000 in
lemma test_twenty : ∀ i : Fin 5, ∀ j : Fin 4,
    (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0) ∨
    ((witness i j) ^ 7 = 1 ∧ witness i j ≠ 1) := by decide +kernel

def EitherSide (H : GP) (x : P) := x ∈ H ∨ MulAut.conj v x ∈ H

lemma choices (hs : s ∈ H) (hr : r ∈ H) (h7 : ¬ 7 ∣ Nat.card H) (hx : f i j ∈ H) :
    (j = 2 ∧ f i j = f 3 2) ∨ (j ≠ 0 ∧ EitherSide H (f 4 1)) ∨
      EitherSide H (f 2 0) := by
  rcases test_twenty i j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ho,hn⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨by decide,Or.inl hx⟩)
  · have h : MulAut.conj v (f 4 1) = r^3 * f 3 1 := by decide
    exact Or.inr (Or.inl ⟨by decide,Or.inr (h.symm ▸ H.mul_mem (H.pow_mem hr 3) hx)⟩)
  · have h : f 4 1 = (r * f 1 3)⁻¹ := by decide
    exact Or.inr (Or.inl ⟨by decide,Or.inl (h.symm ▸ H.inv_mem (H.mul_mem hr hx))⟩)
  · have h : MulAut.conj v (f 4 1) = (f 3 3)⁻¹ := by decide
    exact Or.inr (Or.inl ⟨by decide,Or.inr (h.symm ▸ H.inv_mem hx)⟩)
  · exact Or.inr (Or.inr (Or.inl hx))
  · have h : MulAut.conj v (f 2 0) = r^2 * f 3 0 := by decide
    exact Or.inr (Or.inr (Or.inr (h.symm ▸ H.mul_mem (H.pow_mem hr 2) hx)))
  · have he : orderOf (witness i j) = 7 := orderOf_eq_prime ho hn
    have hd := card_dvd_of_le (zpowers_le.mpr (witness_mem hs hr hx))
    rw [Nat.card_zpowers,he] at hd
    exact (h7 hd).elim

/-- Include the normalizer of the eleven-cycle and one extra generator. -/
def generated (x : P) : GP := span [enc s,enc r,enc x]

lemma generated_le {x : P} (hs : s ∈ H) (hr : r ∈ H) (hx : x ∈ H) : generated x ≤ H := by
  apply (closure_le _).mpr
  intro p hp
  simp only [Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false,
    enc_inj.eq_iff] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

abbrev small := generated (f 3 2)
abbrev medium := generated (f 4 1)
abbrev large := generated (f 2 0)

def smallChain : Chain := [
  ⟨0,[0x1ba987654320,0x84b73a629510,0x2754a3986b01],0x200001122203142312020b,0x225b0b⟩,
  ⟨1,[0x1ba987654320,0x84b73a629510],0x1110212010212011a,0x413⟩,
  ⟨2,[0x84b73a629510],0x4,0x0⟩]

set_option maxHeartbeats 2000000 in
lemma small_card : Nat.card small = 660 := by
  have h := (valid_sound (c := smallChain) (by decide +kernel)).card
  exact h.trans (by rfl)

def mediumChain : Chain := [
  ⟨0,[0x1ba987654320,0x84b73a629510,0x29a647b85301],0x200001110212032323030b,0xa2bb0b⟩,
  ⟨1,[0x1ba987654320,0x3a978426b510],0x1110212000000000a,0x614607⟩,
  ⟨2,[0x5a4b29867310,0x95248637ab10],0x11102120313110009,0x418010⟩,
  ⟨3,[0x9365ab487210,0x39a46758b210],0x111021205,0x0⟩]

set_option maxHeartbeats 2000000 in
lemma medium_card : Nat.card medium = 7920 := by
  have h := (valid_sound (c := mediumChain) (by decide +kernel)).card
  exact h.trans (by rfl)

def largeChain : Chain := [
  ⟨0,[0x1ba987654320,0x84b73a629510,0x2b456938a701],0x200001122203142404031b,0x618b0b⟩,
  ⟨1,[0x1ba987654320,0xb126478a5930],0x111110212010212020a,0x614908⟩,
  ⟨2,[0x9ab425683710,0x846b52937a10],0x11111110212031209,0x210419⟩,
  ⟨3,[0x9b374856a210,0x3b6a74958210],0x111010101011118,0x13⟩,
  ⟨4,[0x7b4659a83210,0x697a854b3210],0x1110212020317,0x0⟩]

set_option maxHeartbeats 2000000 in
lemma large_card : Nat.card large = 95040 := by
  have h := (valid_sound (c := largeChain) (by decide +kernel)).card
  exact h.trans (by rfl)

end Twelve.Prim

namespace Twelve

open Equiv Subgroup MulAction OMA.S_oeis_a002106

def Related (H K : GP) : Prop := ∃ g : P, H.map (MulAut.conj g) = K

lemma related_of_eq {H K : GP} (he : H = K) : Related H K := by
  refine ⟨1,?_⟩
  rw [he]
  ext x
  simp [Subgroup.mem_map]

lemma Related.trans {H K L : GP} (h : Related H K) (k : Related K L) : Related H L := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := k
  refine ⟨f*g,?_⟩
  rw [map_map]
  congr 1

lemma mono_size {H K : GP} (h : H ≤ K) : Nat.card H ≤ Nat.card K :=
  Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h)

lemma extra {H K : GP} (hl : Nat.card K < Nat.card H) : ∃ x ∈ H, x ∉ K := by
  by_contra! h
  exact (not_le_of_gt hl) (mono_size h)

namespace Prim

variable {H : GP} {x : P}

lemma orient (hs : s ∈ H) (hr : r ∈ H) (hx : EitherSide H x) :
    ∃ g : P, generated x ≤ H.map (MulAut.conj g) := by
  rcases hx with hx | hx
  · obtain ⟨g,hg⟩ := related_of_eq (rfl : H = H)
    exact ⟨g,hg.symm ▸ generated_le hs hr hx⟩
  refine ⟨v,generated_le ?_ ?_ ?_⟩
  · exact ⟨s⁻¹,H.inv_mem hs,show MulAut.conj v s⁻¹ = s by decide⟩
  · exact ⟨r,hr,show MulAut.conj v r = r by decide⟩
  · refine ⟨MulAut.conj v x,hx,?_⟩
    change MulAut.conj v (MulAut.conj v x) = x
    rw [← MulAut.mul_apply,← map_mul,show v*v = 1 by decide,map_one,MulAut.one_apply]

lemma compare (hs : s ∈ H) (hr : r ∈ H) (hx : EitherSide H x) :
    Nat.card (generated x) ≤ Nat.card H := by
  obtain ⟨g,hg⟩ := orient hs hr hx
  have h := mono_size hg
  rwa [card_map_of_injective (MulAut.conj g).injective] at h

lemma identify (hs : s ∈ H) (hr : r ∈ H) (hx : EitherSide H x)
    (hc : Nat.card H = Nat.card (generated x)) : Related H (generated x) := by
  obtain ⟨g,hg⟩ := orient hs hr hx
  exact ⟨g,(eq_of_le_of_card_ge hg (by rw [card_map_of_injective (MulAut.conj g).injective,hc])).symm⟩

lemma pick (hl : Nat.card (inN (baseGroup H) r) < Nat.card (inN H r)) :
    ∃ x ∈ inN H r, x ∉ T := by
  obtain ⟨x,hx,hn⟩ := extra hl
  exact ⟨x,hx,fun h => hn ⟨hx.1,hx.2,h.2.2⟩⟩

/-- Once the normalizer in the stabilizer is larger than the rotations,
we can avoid the entire coset giving the smallest group. -/
lemma pick_other (ha : H ≤ A)
    (hl : Nat.card (inN (baseGroup H) r) < Nat.card (inN H r))
    (hd : 5 < Nat.card (inN (baseGroup H) r)) :
    ∃ x ∈ inN H r, x ∉ T ∧ ∀ a ∈ C r, a * f 3 2 ≠ x := by
  obtain ⟨x,hx,hxT⟩ := pick hl
  by_cases he : ∃ a ∈ C r, a * f 3 2 = x
  · obtain ⟨a,ha',rfl⟩ := he
    obtain ⟨d,hd',hdc⟩ := extra (show Nat.card (C r) < Nat.card (inN (baseGroup H) r) by
      rwa [cardC,ro])
    have hdH : d ∈ inN H r := ⟨hd'.1,hd'.2.1⟩
    have hdT : d ∈ T := ⟨hd'.1,ha hd'.2.1,hd'.2.2⟩
    refine ⟨_,(inN H r).mul_mem hdH hx,fun h => hxT ?_,?_⟩
    · simpa using T.mul_mem (T.inv_mem hdT) h
    · intro b hb he
      rw [← mul_assoc] at he
      have hba : b = d * a := mul_right_cancel he
      exact hdc (by simpa [hba] using (C r).mul_mem hb ((C r).inv_mem ha'))
  · push Not at he
    exact ⟨x,hx,hxT,he⟩

lemma f_mem (hr : r ∈ H) {a x : P} (ha : a ∈ C r) (hx : a*x ∈ H) : x ∈ H := by
  simpa using H.mul_mem (H.inv_mem (zpowers_le.mpr hr ha)) hx

def Possible (H : GP) : Prop :=
  H = small ∨ (Nat.card H = 7920 ∧ EitherSide H (f 4 1)) ∨
    (Nat.card H = 95040 ∧ EitherSide H (f 2 0))

lemma possible (ha : H ≤ A) (hs : s ∈ H) (hr : r ∈ H) (he : e ∉ H)
    (hc : Sizes (Nat.card H) (Nat.card (inN (baseGroup H) r)) (Nat.card (inN H r))) :
    Possible H := by
  have h7 : ¬7 ∣ Nat.card H := by
    rcases hc with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
  have hl : Nat.card (inN (baseGroup H) r) < Nat.card (inN H r) := by
    rcases hc with ⟨_,h,h'⟩ | ⟨_,h,h'⟩ | ⟨_,h,h'⟩ <;> rw [h,h'] <;> decide
  have hU : inN H r ≤ U := inf_le_inf_left _ ha
  rcases hc with ⟨hb,_,_⟩ | ⟨hb,hk,_⟩ | ⟨hb,_,hm⟩
  · obtain ⟨x,hx,hxT⟩ := pick hl
    obtain ⟨a,ha',i,j,rfl⟩ := u_form (hU hx) hxT
    have hi := f_mem hr ha' hx.2
    rcases choices hs hr h7 hi with ⟨_,h⟩ | ⟨_,h⟩ | h
    · rw [h] at hi
      exact Or.inl (eq_of_le_of_card_ge (generated_le hs hr hi)
        (by rw [hb,show Nat.card (generated (f 3 2)) = 660 from small_card])).symm
    · have hm : Nat.card medium ≤ Nat.card H := compare hs hr h
      rw [medium_card,hb] at hm
      contradiction
    · have hm : Nat.card large ≤ Nat.card H := compare hs hr h
      rw [large_card,hb] at hm
      contradiction
  · obtain ⟨x,hx,hxT,havoid⟩ := pick_other ha hl (by rw [hk]; decide)
    obtain ⟨a,ha',i,j,rfl⟩ := u_form (hU hx) hxT
    rcases choices hs hr h7 (f_mem hr ha' hx.2) with ⟨_,h⟩ | ⟨_,h⟩ | h
    · exact (havoid a ha' (by rw [h])).elim
    · exact Or.inr (Or.inl ⟨hb,h⟩)
    · have hm : Nat.card large ≤ Nat.card H := compare hs hr h
      rw [large_card,hb] at hm
      contradiction
  · have hd : Disjoint (C e) (inN H r) :=
      prime_disjoint (by rw [eo]; decide) (fun h => he h.2)
    obtain ⟨a,ha',b,hb',hab⟩ := factor_full hd (zpowers_le.mpr (tU eT)) hU
      (by rw [cardC,eo,hm,u_size]) wU
    obtain ⟨i,hi⟩ := short_power eo ((C e).inv_mem ha')
    have hx : f i 0 ∈ H := by
      rw [f,show (0 : Fin 4).val = 0 by rfl,pow_zero,mul_one,hi,← hab,inv_mul_cancel_left]
      exact hb'.2
    rcases choices hs hr h7 hx with ⟨h,_⟩ | ⟨h,_⟩ | h
    · exact absurd h (by decide)
    · exact absurd rfl h
    · exact Or.inr (Or.inr ⟨hb,h⟩)

end Prim
end Twelve

namespace Twelve

open Equiv Subgroup MulAction OMA.S_oeis_a002106

lemma trans_map {G : GP} (ht : TransitiveSubgroup 12 G) (u : P) :
    TransitiveSubgroup 12 (G.map (MulAut.conj u)) := by
  intro x y
  obtain ⟨x,rfl⟩ := u.surjective x
  obtain ⟨y,rfl⟩ := u.surjective y
  obtain ⟨p,hp,rfl⟩ := ht x y
  exact ⟨MulAut.conj u p,⟨p,hp,rfl⟩,conj_pt u p x⟩

namespace Prim

local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

variable {G : GP}

/-- The odd element v exchanges the two orientations. Only the smallest
proper even group can be stable under this operation. -/
lemma both_sides {x : P} (hv : v ∈ G) (hx : EitherSide (A ⊓ G) x) :
    x ∈ (A ⊓ G : GP) ∧ MulAut.conj v x ∈ (A ⊓ G : GP) := by
  have h {u : P} (hu : u ∈ (A ⊓ G : GP)) : MulAut.conj v u ∈ (A ⊓ G : GP) := by
    refine ⟨?_,G.mul_mem (G.mul_mem hv hu.2) (G.inv_mem hv)⟩
    change MulAut.conj v u ∈ A
    rw [Perm.mem_alternatingGroup, MulAut.conj_apply]
    simp [Perm.mem_alternatingGroup.mp hu.1]
  rcases hx with h₁ | h₁
  · exact ⟨h₁,h h₁⟩
  · have h₂ := h h₁
    rw [← MulAut.mul_apply,← map_mul,show v*v = 1 by decide,map_one,MulAut.one_apply] at h₂
    exact ⟨h₂,h₁⟩

abbrev extended := small ⊔ C v

lemma odd_case (hv : v ∈ G) (hr : r ∈ (A ⊓ G : GP)) (he : e ∉ (A ⊓ G : GP))
    (hc : Possible (A ⊓ G)) : G = extended := by
  let H : GP := A ⊓ G
  rcases hc with h | ⟨_,h⟩ | ⟨_,h⟩
  · have hlow : 2 * Nat.card H ≤ Nat.card (H ⊔ C v : GP) := by
      have ho : orderOf v = 2 := orderOf_eq_prime (by decide) (by decide)
      have hd : Disjoint (C v) H := prime_disjoint (by rw [ho]; decide) (fun hv => vo hv.1)
      have hb := card_le_product hd (le_sup_right : C v ≤ H ⊔ C v) le_sup_left
      rwa [cardC,ho] at hb
    rw [extended,← h]
    apply Eq.symm
    apply eq_of_le_of_card_ge (sup_le inf_le_right (zpowers_le.mpr hv))
    rw [double_card (fun h => vo (h hv))]
    exact hlow
  · obtain ⟨hx,hy⟩ := both_sides hv h
    have hw : e = ((r^3)⁻¹ * MulAut.conj v (f 4 1) * (f 4 1)⁻¹)⁻¹ := by decide
    exact (he (hw.symm ▸ H.inv_mem (H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hr 3))
      hy) (H.inv_mem hx)))).elim
  · obtain ⟨hx,hy⟩ := both_sides hv h
    have hw : e = (r^2)⁻¹ * MulAut.conj v (f 2 0) * (f 2 0)⁻¹ := by decide
    exact (he (hw.symm ▸ H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hr 2)) hy)
      (H.inv_mem hx))).elim

def reps : List GP := [small,extended,medium,large,A,⊤]

lemma with_shift (ht : TransitiveSubgroup 12 G) (hs : s ∈ G) :
    ∃ K ∈ reps, Related G K := by
  by_cases h : A ≤ G
  · rcases over_alt h with h|h
    · exact ⟨A,by simp [reps],related_of_eq h⟩
    · exact ⟨⊤,by simp [reps],related_of_eq h⟩
  have h₁ : s ∈ (A ⊓ G : GP) := ⟨se,hs⟩
  have ht' := even_transitive hs ht
  obtain ⟨hr,hc⟩ := rotate inf_le_left h₁ ht'
  have he := excludes h₁ ht' hr (fun he => h (he.trans inf_le_right))
  have hp := possible inf_le_left h₁ hr he (sizes inf_le_left h₁ ht' hr he hc)
  by_cases ho : G ≤ A
  · rw [inf_of_le_right ho] at hp
    rcases hp with hp|⟨hn,hp⟩|⟨hn,hp⟩
    · exact ⟨small,by simp [reps],related_of_eq hp⟩
    · exact ⟨medium,by simp [reps],identify hs hr.2 hp (hn.trans medium_card.symm)⟩
    · exact ⟨large,by simp [reps],identify hs hr.2 hp (hn.trans large_card.symm)⟩
  · exact ⟨extended,by simp [reps],related_of_eq (odd_case (has_v hs ht ho) hr he hp)⟩

/-- The primitive groups of degree twelve have at most six classes. -/
theorem cover (G : GP) (ht : TransitiveSubgroup 12 G) [IsPreprimitive G X] :
    ∃ K ∈ reps, Related G K := by
  have hd : 11 ∣ Nat.card G := by
    rw [base_size ht,baseGroup,base_card]
    exact dvd_mul_of_dvd_right (Subdegrees.stabilizer_eleven G) _
  obtain ⟨x,hx,hxo⟩ := prime_element hd
  have hc : IsConj x s := ((s_cycle hxo).isConj_iff (s_cycle so)).mpr
    (by rw [← (s_cycle hxo).orderOf, ← (s_cycle so).orderOf,hxo,so])
  obtain ⟨g,he⟩ := isConj_iff.mp hc
  obtain ⟨K,hK,hg⟩ := with_shift (trans_map ht g) ⟨x,hx,he⟩
  exact ⟨K,hK,Related.trans ⟨g,rfl⟩ hg⟩

end Prim
end Twelve

namespace Twelve

open Equiv Subgroup

/-! ## The abelian part of the wreath products

For block sizes two, three and four, take the regular group of translations
in each block, elementary abelian of exponent two or three. We certify the
short addition table and the map reading a vector from the images of the
first point of each block. The latter is used only on translations.
-/

noncomputable def readPerm (a : ℕ) : P := Function.invFun enc a

lemma read_enc (x : P) : readPerm (enc x) = x := Function.leftInverse_invFun enc_inj _

lemma enc_read {a : ℕ} (h : legal a) : enc (readPerm a) = a := by
  obtain ⟨x,rfl⟩ := legal_sound h
  rw [read_enc]

lemma read_mem {gs : List ℕ} {g : ℕ} (hl : legal g) (hg : g ∈ gs) : readPerm g ∈ span gs :=
  gen_mem (by rwa [enc_read hl])

lemma inverse_digits {g : P} (h : legal (enc g)) {i : ℕ} (hi : i < 12) :
    atD (revCode (enc g)) i = atD (enc g⁻¹) i := by
  simp only [legal,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,mem_pts] at h
  have he := (h.2 (g⁻¹ (pt i)).val (g⁻¹ (pt i)).isLt).2
  rw [img] at he
  have hx : g (g⁻¹ (pt i)) = pt i := by simp
  rwa [hx,val_pt hi, ← digit g⁻¹ hi] at he

lemma span_le {L : List ℕ} {H : GP} (h : ∀ x : P, enc x ∈ L → x ∈ H) : span L ≤ H :=
  (closure_le _).mpr h

def flag (m i : ℕ) := m.testBit i
def bit (i : ℕ) := 1 <<< i
def mask (l : List ℕ) := l.foldr (fun i m => bit i ||| m) 0

lemma flag_or (x y i : ℕ) : flag (x ||| y) i = true ↔ flag x i = true ∨ flag y i = true := by
  simp [flag,Nat.testBit_or]

lemma flag_bit (i j : ℕ) : flag (bit i) j = true ↔ i = j := by
  simp [flag,bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

lemma flag_mask (l : List ℕ) (i : ℕ) : flag (mask l) i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [flag,mask]
  | cons x l ih =>
    change flag (bit x ||| mask l) i = true ↔ _
    rw [flag_or,flag_bit,ih,List.mem_cons,eq_comm (a := x)]

structure Pool where
  k : ℕ
  b : ℕ
  n : ℕ
  data : ℕ

namespace Pool

variable (p : Pool)

def code (i : ℕ) := (p.data >>> (48*i)) % 281474976710656
def add (x y : ℕ) : ℕ :=
  if p.k = 3 then
    (x+y)%3 + 3*((x/3+y/3)%3 + 3*((x/9+y/9)%3 + 3*((x/27+y/27)%3)))
  else x ^^^ y

def idx (a : ℕ → ℕ) : ℕ :=
  a 0 / p.b + p.k * (a 1 / p.b + p.k *
    (if p.b ≤ 2 then 0 else a 2 / p.b + p.k *
      (if p.b ≤ 3 then 0 else a 3 / p.b + p.k *
        (if p.b ≤ 4 then 0 else a 4 / p.b + p.k * (a 5 / p.b)))))

def act (g i : ℕ) : ℕ :=
  p.idx (fun j => atD g (atD (p.code i) (atD (revCode g) j)))

def neg (x : ℕ) := if p.k = 3 then p.add x x else x

def ok : Bool :=
  decide (0 < p.n) && p.code 0 == eid && (List.range p.n).all (fun i =>
    legal (p.code i) && p.idx (atD (p.code i)) == i && p.add i (p.neg i) == 0 &&
    (List.range p.n).all (fun j =>
      decide (p.add i j < p.n) && p.add i j == p.add j i &&
      cp (p.code i) (p.code j) == p.code (p.add i j)))

noncomputable def tr (i : ℕ) := readPerm (p.code i)
def V : GP := span ((List.range p.n).map p.code)

structure Good : Prop where
  pos : 0 < p.n
  zero : p.tr 0 = 1
  legal : ∀ i < p.n, Twelve.legal (p.code i)
  inverse : ∀ i < p.n, p.add i (p.neg i) = 0
  recover : ∀ i < p.n, p.idx (atD (p.code i)) = i
  bound : ∀ i < p.n, ∀ j < p.n, p.add i j < p.n
  comm : ∀ i < p.n, ∀ j < p.n, p.add i j = p.add j i
  prod : ∀ i < p.n, ∀ j < p.n, p.tr (p.add i j) = p.tr i * p.tr j

theorem good (h : p.ok) : p.Good := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at h
  have hl := fun i hi => (h.2 i hi).1.1.1
  have hj := fun i hi j hj => (h.2 i hi).2 j hj
  refine ⟨h.1.1,?_,hl,fun i hi => (h.2 i hi).1.2,fun i hi => (h.2 i hi).1.1.2,
    fun i hi j hb => (hj i hi j hb).1.1,
    fun i hi j hb => (hj i hi j hb).1.2,?_⟩
  · apply enc_inj
    rw [tr,enc_read (hl 0 h.1.1),h.1.2,enc_one]
  · intro i hi j hb
    apply enc_inj
    rw [← cp_enc,tr,tr,tr,enc_read (hl _ (hj i hi j hb).1.1),enc_read (hl i hi),
      enc_read (hl j hb),(hj i hi j hb).2]

namespace Good

variable {p}

lemma enc_tr (h : p.Good) {i : ℕ} (hi : i < p.n) : enc (p.tr i) = p.code i := enc_read (h.legal i hi)

lemma mem (h : p.Good) {i : ℕ} (hi : i < p.n) : p.tr i ∈ p.V :=
  gen_mem (by rw [h.enc_tr hi]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

lemma repr (h : p.Good) {x : P} (hx : x ∈ p.V) : ∃ i < p.n, p.tr i = x := by
  refine span_induct (m := fun x => ∃ i < p.n, p.tr i = x) hx ⟨0,h.pos,h.zero⟩ ?_
  rintro g hg x ⟨j,hj,rfl⟩
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hg
  have hi := List.mem_range.mp hi
  exact ⟨_,h.bound i hi j hj,(h.prod i hi j hj).trans (by rw [enc_inj ((h.enc_tr hi).trans he)])⟩

lemma abelian (h : p.Good) {x y : P} (hx : x ∈ p.V) (hy : y ∈ p.V) : x*y = y*x := by
  obtain ⟨i,hi,rfl⟩ := h.repr hx
  obtain ⟨j,hj,rfl⟩ := h.repr hy
  rw [← h.prod i hi j hj,← h.prod j hj i hi,h.comm i hi j hj]

lemma act_eq (h : p.Good) {g : P} (hl : Twelve.legal (enc g)) {i : ℕ} (hi : i < p.n) :
    p.act (enc g) i = p.idx (atD (enc (MulAut.conj g (p.tr i)))) := by
  have he (j : ℕ) (hj : j < 12) :
      atD (enc g) (atD (p.code i) (atD (revCode (enc g)) j)) =
        atD (enc (MulAut.conj g (p.tr i))) j := by
    rw [inverse_digits hl hj, ← h.enc_tr hi,digit _ hj,img,img,digit _ hj]
    rfl
  simp only [act,idx,he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide),
    he 4 (by decide),he 5 (by decide)]

lemma act_mem (h : p.Good) {g : P} (hl : Twelve.legal (enc g)) (hg : g ∈ normalizer (p.V : Set P))
    {i : ℕ} (hi : i < p.n) :
    p.act (enc g) i < p.n ∧ p.tr (p.act (enc g) i) = MulAut.conj g (p.tr i) := by
  have hm : MulAut.conj g (p.tr i) ∈ p.V :=
    (mem_normalizer_iff.mp hg _).mp (h.mem hi)
  obtain ⟨j,hj,he⟩ := h.repr hm
  rw [h.act_eq hl hi,← he,h.enc_tr hj,h.recover j hj]
  exact ⟨hj,rfl⟩

end Good
end Pool
end Twelve

namespace Twelve
def p22d4 : Pool := ⟨2,2,4,0x98ba547610329ab856741230b89a74563012ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p22d4_good : p22d4.Good := p22d4.good (by decide +kernel)

def p22d6 : Pool := ⟨2,2,4,0xba7698541032ba7896541230ba9678543012ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p22d6_good : p22d6.Good := p22d6.good (by decide +kernel)

def p32d6 : Pool := ⟨3,2,9,0x9876ba321054967ab83014529a78b634125078b69a12503476ba981054327ab896145230b8967a523014b69a78503412ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p32d6_good : p32d6.Good := p32d6.good (by decide +kernel)

def p23d6 : Pool := ⟨2,3,8,0x876ba9210543879ba62135408a6b792405138a9b76243510b768a9510243b798a6513240ba6879540213ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p23d6_good : p23d6.Good := p23d6.good (by decide +kernel)

def p23d12 : Pool := ⟨2,3,8,0xba9876210543ba9876213540ba9876240513ba9876243510ba9876510243ba9876513240ba9876540213ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p23d12_good : p23d12.Good := p23d12.good (by decide +kernel)

def p33d12 : Pool := ⟨3,3,27,0xba9543210876ba9540216873ba9546213870ba9513270846ba9510276843ba9516273840ba9573240816ba9570246813ba9576243810ba9243810576ba9240816573ba9246813570ba9213870546ba9210876543ba9216873540ba9273840516ba9270846513ba9276843510ba9843510276ba9840516273ba9846513270ba9813570246ba9810576243ba9816573240ba9873540216ba9870546213ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p33d12_good : p33d12.Good := p33d12.good (by decide +kernel)

def p43d12 : Pool := ⟨4,3,64,0x210543876ba9213540879ba6216549870ba3219546873ba02405138a6b792435108a9b762465198a0b732495168a3b702705a3816b492735a0819b462765a9810b432795a6813b402a0573846b192a3570849b162a6579840b132a9576843b10510243b768a9513240b798a6516249b708a3519246b738a0540213ba6879543210ba9876546219ba0873549216ba38705702a3b168495732a0b198465762a9b108435792a6b138405a0273b468195a3270b498165a6279b408135a9276b43810810b432765a9813b402795a6816b492705a3819b462735a0840b132a6579843b102a9576846b192a0573849b162a3570870ba3216549873ba0219546876ba9210543879ba62135408a0b732465198a3b702495168a6b792405138a9b76243510b108435762a9b138405792a6b168495702a3b198465732a0b408135a6279b438105a9276b468195a0273b498165a3270b708a3516249b738a0519246b768a9510243b798a6513240ba0873546219ba3870549216ba6879540213ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p43d12_good : p43d12.Good := p43d12.good (by decide +kernel)

def p24d12 : Pool := ⟨2,4,16,0xba9832107654ba9832147650ba9832507614ba9832547610ba9836107254ba9836147250ba9836507214ba9836547210ba9872103654ba9872143650ba9872503614ba9872543610ba9876103254ba9876143250ba9876503214ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p24d12_good : p24d12.Good := p24d12.good (by decide +kernel)

def p34d12 : Pool := ⟨3,4,81,0x76543210ba9876503218ba9476583214ba9076143290ba5876103298ba5476183294ba5076943250ba1876903258ba1476983254ba1072543a10b69872503a18b69472583a14b69072143a90b65872103a98b65472183a94b65072943a50b61872903a58b61472983a54b6107a543610b2987a503618b2947a583614b2907a143690b2587a103698b2547a183694b2507a943650b2187a903658b2147a983654b2103654b2107a983650b2187a943658b2147a903614b2907a583610b2987a543618b2947a503694b2507a183690b2587a143698b2547a103254ba1076983250ba1876943258ba1476903214ba9076583210ba9876543218ba9476503294ba5076183290ba5876143298ba5476103a54b61072983a50b61872943a58b61472903a14b69072583a10b69872543a18b69472503a94b65072183a90b65872143a98b6547210b65472103a98b65072183a94b65872143a90b61472903a58b61072983a54b61872943a50b69472503a18b69072583a14b69872543a10b2547a103698b2507a183694b2587a143690b2147a903658b2107a983654b2187a943650b2947a503618b2907a583614b2987a543610ba5476103298ba5076183294ba5876143290ba1476903258ba1076983254ba1876943250ba9476503218ba9076583214ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p34d12_good : p34d12.Good := p34d12.good (by decide +kernel)

def p26d12 : Pool := ⟨2,6,64,0x543210ba9876543216ba9870543270ba9816543276ba9810543810ba9276543816ba9270543870ba9216543876ba9210549210ba3876549216ba3870549270ba3816549276ba3810549810ba3276549816ba3270549870ba3216549876ba32105a3210b498765a3216b498705a3270b498165a3276b498105a3810b492765a3816b492705a3870b492165a3876b492105a9210b438765a9216b438705a9270b438165a9276b438105a9810b432765a9816b432705a9870b432165a9876b43210b432105a9876b432165a9870b432705a9816b432765a9810b438105a9276b438165a9270b438705a9216b438765a9210b492105a3876b492165a3870b492705a3816b492765a3810b498105a3276b498165a3270b498705a3216b498765a3210ba3210549876ba3216549870ba3270549816ba3276549810ba3810549276ba3816549270ba3870549216ba3876549210ba9210543876ba9216543870ba9270543816ba9276543810ba9810543276ba9816543270ba9870543216ba9876543210⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem p26d12_good : p26d12.Good := p26d12.good (by decide +kernel)

end Twelve

namespace Twelve.Pool

open Equiv Subgroup

variable {p : Pool} {gs : List ℕ} {H : GP}

/-- All generators of the quotient have lifts in H. -/
structure Lifts (p : Pool) (gs : List ℕ) (H : GP) : Prop where
  good : p.Good
  legal : gs.all Twelve.legal
  normal : span gs ≤ normalizer (p.V : Set P)
  hits : ∀ g ∈ gs, ∃ u ∈ p.V, u * readPerm g ∈ H

lemma Lifts.invariant (h : Lifts p gs H) (d : ℕ) {i : ℕ} (hi : i < p.n) :
    p.act (nth gs d) i < p.n ∧ (p.tr (p.act (nth gs d) i) ∈ H ↔ p.tr i ∈ H) := by
  have hh : nth gs d ∈ gs ∨ nth gs d = eid := by
    unfold nth
    cases he : gs[d]? with
    | none => exact Or.inr rfl
    | some a => exact Or.inl (List.mem_of_getElem? he)
  rcases hh with hg|hg
  · have hl := List.all_eq_true.mp h.legal _ hg
    have hn := h.normal (read_mem hl hg)
    obtain ⟨u,hu,hh⟩ := h.hits _ hg
    let g := readPerm (nth gs d)
    have he : enc g = nth gs d := enc_read hl
    have hm := h.good.act_mem (g := g) (by rw [he]; exact hl) hn hi
    rw [he] at hm
    refine ⟨hm.1,?_⟩
    have hc : MulAut.conj g (p.tr i) ∈ p.V := by rw [← hm.2]; exact h.good.mem hm.1
    have hc' : MulAut.conj (u*g) (p.tr i) = MulAut.conj g (p.tr i) := by
      rw [map_mul,MulAut.mul_apply,MulAut.conj_apply u,h.good.abelian hu hc,
        mul_inv_cancel_right]
    rw [hm.2,← hc']
    exact (mem_normalizer_iff.mp (le_normalizer hh) _).symm
  · rw [hg,← enc_one]
    have hm := h.good.act_mem (g := 1) (by decide) (one_mem _) hi
    exact ⟨hm.1,by rw [hm.2,map_one,MulAut.one_apply]⟩

/-- A traversal of a part of an orbit on the vectors. At each edge we
record the source and the index of a quotient generator. -/
def walk (p : Pool) (gs : List ℕ) (s : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => if s < p.n then bit s else 0
  | n+1,c =>
    let m := walk p gs s n (c >>> 10)
    if flag m (c % 128) then m ||| bit (p.act (nth gs ((c >>> 7) % 8)) (c % 128)) else m

lemma walk_sound (h : Lifts p gs H) (s n c : ℕ) :
    ∀ i, flag (p.walk gs s n c) i → i < p.n ∧ (p.tr i ∈ H ↔ p.tr s ∈ H) := by
  induction n generalizing c with
  | zero =>
    rw [walk]
    split
    · intro i hi
      rw [← (flag_bit _ _).mp hi]
      exact ⟨by assumption,Iff.rfl⟩
    · simp [flag]
  | succ n ih =>
    rw [walk]
    split
    · rename_i hs
      intro i hi
      rcases (flag_or _ _ _).mp hi with hi | hi
      · exact ih _ _ hi
      obtain ⟨hl,he⟩ := ih _ _ hs
      rw [← (flag_bit _ _).mp hi]
      have ht := h.invariant ((c >>> 7) % 8) hl
      exact ⟨ht.1,ht.2.trans he⟩
    · exact ih _

/-- The pair of bit masks records vectors known to be in and out.
A failed test is a pair in the group whose sum was excluded. -/
abbrev Marks := ℕ × ℕ

def Fits (p : Pool) (H : GP) (m : Marks) : Prop :=
  (∀ i, flag m.1 i → i < p.n ∧ p.tr i ∈ H) ∧
  (∀ i, flag m.2 i → i < p.n ∧ p.tr i ∉ H)

def tests (p : Pool) (m : Marks) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,c =>
    let x := c % 128
    let y := (c >>> 7) % 128
    !(flag m.1 x && flag m.1 y && flag m.2 (p.add x y)) && tests p m n (c >>> 14)

lemma Fits.tests (hp : p.Good) {m : Marks} (h : p.Fits H m) (n c : ℕ) : p.tests m n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Pool.tests]
    simp only [ih,Bool.and_true,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hh
    simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨hx,hy⟩,hz⟩ := hh
    obtain ⟨hx,hm⟩ := h.1 _ hx
    obtain ⟨hy,hn⟩ := h.1 _ hy
    apply (h.2 _ hz).2
    rw [hp.prod _ hx _ hy]
    exact H.mul_mem hm hn

def branch (p : Pool) (gs : List ℕ) (a : ℕ × ℕ) (m : Marks) : List Marks :=
  let u := p.walk gs (a.1 % 128) ((a.1 >>> 7) % 128) (a.1 >>> 14)
  [(m.1 ||| u,m.2),(m.1,m.2 ||| u)].filter (fun z => p.tests z (a.2 % 128) (a.2 >>> 7))

lemma branch_sound (h : Lifts p gs H) (a : ℕ × ℕ) {m : Marks} (hm : p.Fits H m) :
    ∃ z ∈ p.branch gs a m, p.Fits H z := by
  let t := a.1 % 128
  let u := p.walk gs t ((a.1 >>> 7) % 128) (a.1 >>> 14)
  have hw := walk_sound h t ((a.1 >>> 7) % 128) (a.1 >>> 14)
  by_cases he : p.tr t ∈ H
  · have hf : p.Fits H (m.1 ||| u,m.2) := by
      refine ⟨fun i hi => ?_,hm.2⟩
      rcases (flag_or _ _ _).mp hi with hi|hi
      · exact hm.1 i hi
      exact ⟨(hw i hi).1,(hw i hi).2.mpr he⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_self,hf.tests h.good _ _⟩,hf⟩
  · have hf : p.Fits H (m.1,m.2 ||| u) := by
      refine ⟨hm.1,fun i hi => ?_⟩
      rcases (flag_or _ _ _).mp hi with hi|hi
      · exact hm.2 i hi
      exact ⟨(hw i hi).1,mt (hw i hi).2.mp he⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self,
      hf.tests h.good _ _⟩,hf⟩

def scan (p : Pool) (gs : List ℕ) : List (ℕ × ℕ) → List Marks
  | [] => [(bit 0,0)]
  | a::l => (scan p gs l).flatMap (p.branch gs a)

lemma scan_sound (h : Lifts p gs H) (l : List (ℕ × ℕ)) :
    ∃ m ∈ p.scan gs l, p.Fits H m := by
  induction l with
  | nil =>
    refine ⟨_,List.mem_cons_self,fun i hi => ?_,by simp [flag]⟩
    rw [← (flag_bit _ _).mp hi,h.good.zero]
    exact ⟨h.good.pos,H.one_mem⟩
  | cons a l ih =>
    obtain ⟨m,hm,hf⟩ := ih
    obtain ⟨z,hz,hg⟩ := branch_sound h a hf
    exact ⟨z,List.mem_flatMap.mpr ⟨m,hm,hz⟩,hg⟩

def complete (p : Pool) (m : Marks) : Bool :=
  m.1 ||| m.2 == mask (List.range p.n)

def Kernel (p : Pool) (H : GP) (k : ℕ) : Prop :=
  ∀ i, flag k i = true ↔ i < p.n ∧ p.tr i ∈ H

lemma Fits.kernel {m : Marks} (h : p.Fits H m) (hc : p.complete m) : p.Kernel H m.1 := by
  intro i
  refine ⟨h.1 i,fun ⟨hi,hm⟩ => ?_⟩
  have hflag := (flag_mask _ i).mpr (List.mem_range.mpr hi)
  rw [← beq_iff_eq.mp hc,flag_or] at hflag
  exact hflag.resolve_right (fun ht => (h.2 i ht).2 hm)

end Twelve.Pool

namespace Twelve

open Equiv Subgroup

/-- A short packed list of nonnegative integers. -/
def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,c => c % (2^w) :: unpack w n (c >>> w)

def vecs (c : ℕ) := unpack 7 (c % 8) (c >>> 3)
def skipVecs (c : ℕ) := c >>> (3+7*(c % 8))

def raiseCode (x : ℕ) : ℕ → ℕ
  | 0 => eid
  | n+1 => times x (raiseCode x n)

lemma raise_enc (x : P) (n : ℕ) : raiseCode (enc x) n = enc (x ^ n) := by
  induction n with
  | zero => rw [raiseCode,pow_zero,enc_one]
  | succ n ih => rw [raiseCode,ih,times_enc,pow_succ']

namespace Pool

variable {p : Pool} {H : GP} {k : ℕ}

def expand (p : Pool) : List ℕ → List ℕ → List ℕ
  | [],l => l
  | b::bs,l =>
    let m := p.expand bs l
    let r := m.map (p.add b)
    if p.k = 3 then m ++ (r ++ r.map (p.add b)) else m ++ r

lemma expand_ind {f : ℕ → Prop} {bs l : List ℕ}
    (h : ∀ i ∈ l, f i) (step : ∀ b ∈ bs, ∀ i, f i → f (p.add b i)) :
    ∀ i ∈ p.expand bs l, f i := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    have h₁ := ih (fun t ht => step t (List.mem_cons_of_mem _ ht))
    have lift {s : List ℕ} (hs : ∀ i ∈ s, f i) : ∀ i ∈ s.map (p.add b), f i := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact step b List.mem_cons_self _ (hs j hj)
    rw [expand]
    split
    · exact List.forall_mem_append.mpr ⟨h₁,List.forall_mem_append.mpr
        ⟨lift h₁,lift (lift h₁)⟩⟩
    · exact List.forall_mem_append.mpr ⟨h₁,lift h₁⟩

def basisOK (p : Pool) (k : ℕ) (bs : List ℕ) : Bool :=
  bs.all (flag k) && mask (p.expand bs [0]) == k

lemma basis_span (hp : p.Good) (hk : p.Kernel H k) {bs : List ℕ} (hb : p.basisOK k bs) :
    span (bs.map p.code) = p.V ⊓ H := by
  simp only [basisOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hb
  have hm := fun b h => (hk b).mp (hb.1 b h)
  apply le_antisymm
  · apply span_le
    intro x hx
    obtain ⟨b,hh,hx⟩ := List.mem_map.mp hx
    obtain ⟨hl,hh⟩ := hm b hh
    rw [← enc_inj ((hp.enc_tr hl).trans hx)]
    exact ⟨hp.mem hl,hh⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := hp.repr hx.1
    have hf := (hk _).mpr ⟨hi,hx.2⟩
    rw [← hb.2,flag_mask] at hf
    suffices ∀ j ∈ p.expand bs [0], j < p.n ∧ p.tr j ∈ span (bs.map p.code) from
      (this i hf).2
    apply expand_ind
    · intro j hj
      rw [List.mem_singleton.mp hj,hp.zero]
      exact ⟨hp.pos,one_mem _⟩
    · rintro b hb i ⟨hi,hm'⟩
      have hl := (hm b hb).1
      refine ⟨hp.bound _ hl _ hi,?_⟩
      rw [hp.prod _ hl _ hi]
      exact (span _).mul_mem (gen_mem (List.mem_map.mpr ⟨b,hb,(hp.enc_tr hl).symm⟩)) hm'

/-- A relator can refute a lift if its value is a translation outside
the putative kernel. No presentation of the quotient is needed. -/
def rejects (p : Pool) (k a : ℕ) : Bool :=
  let i := p.idx (atD a)
  decide (i < p.n) && p.code i == a && !flag k i

lemma not_rejected (hp : p.Good) (hk : p.Kernel H k) {a : ℕ} (ha : Known H a) :
    (!p.rejects k a) = true := by
  obtain ⟨x,hx,rfl⟩ := ha
  simp only [rejects,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hh
  have he := enc_inj ((hp.enc_tr hh.1.1).trans hh.1.2)
  have ht := (hk _).mpr ⟨hh.1.1,by rw [he]; exact hx⟩
  exact Bool.noConfusion (ht.symm.trans hh.2)

def delta (p : Pool) (g v : ℕ) := p.add v (p.neg (p.act g v))

lemma Good.neg_ok (hp : p.Good) {v : ℕ} (hv : v < p.n) :
    p.neg v < p.n ∧ p.tr (p.neg v) = (p.tr v)⁻¹ := by
  have hl : p.neg v < p.n := by
    unfold neg
    split
    · exact hp.bound _ hv _ hv
    · exact hv
  refine ⟨hl,?_⟩
  exact eq_inv_of_mul_eq_one_left (by rw [← hp.prod _ hl _ hv,
    hp.comm _ hl _ hv,hp.inverse v hv,hp.zero])

lemma Good.delta_ok (hp : p.Good) {g : ℕ} (hl : Twelve.legal g)
    (hn : readPerm g ∈ normalizer (p.V : Set P)) {v : ℕ} (hv : v < p.n) :
    p.delta g v < p.n ∧ p.tr (p.delta g v) =
      p.tr v * (MulAut.conj (readPerm g) (p.tr v))⁻¹ := by
  have he := hp.act_mem (g := readPerm g) (by rw [enc_read hl]; exact hl) hn hv
  rw [enc_read hl] at he
  have hi := hp.neg_ok he.1
  exact ⟨hp.bound _ hv _ hi.1,by rw [delta,hp.prod _ hv _ hi.1,hi.2,he.2]⟩

lemma Good.fixed (hp : p.Good) {u v : P} (hu : u ∈ p.V) (hv : v ∈ p.V) :
    MulAut.conj v u = u := by rw [MulAut.conj_apply,hp.abelian hv hu,mul_inv_cancel_right]

lemma Good.shift (hp : p.Good) {g : ℕ} (hl : Twelve.legal g)
    (hn : readPerm g ∈ normalizer (p.V : Set P)) {v : ℕ} (hv : v < p.n)
    {u : P} (hu : u ∈ p.V) :
    MulAut.conj (p.tr v) (u * readPerm g) = p.tr (p.delta g v) * (u * readPerm g) := by
  have hd := hp.delta_ok hl hn hv
  rw [map_mul,hp.fixed hu (hp.mem hv),← mul_assoc (p.tr (p.delta g v)),
    hp.abelian (hp.mem hd.1) hu,mul_assoc,hd.2]
  simp [MulAut.conj_apply,mul_assoc]

end Pool
end Twelve

namespace Twelve.Pool

open Equiv Subgroup

/-! ## Choosing lifts up to conjugation

The tail of the list is processed first. For the next generator g, an
allowed translation v has commutators in the kernel with every earlier
generator. Hence conjugation by v preserves the earlier choices, and adds
the commutator of v and g to the new choice. We check that these changes
and the kernel suffice to reach one of the listed representatives from
every vector. The last filter is a power test.
-/

def moves (c : ℕ) := vecs (c >>> 4)
def free (c : ℕ) := vecs (skipVecs (c >>> 4))

def options (p : Pool) (k g c : ℕ) : List ℕ :=
  ((p.expand (free c) [0]).map (fun i => times (p.code i) g)).filter
    (fun a => !p.rejects k (raiseCode a (c % 16)))

def shifts (p : Pool) (k : ℕ) (bs gs : List ℕ) (g c : ℕ) : Bool :=
  (free c).all (fun i => decide (i < p.n)) &&
  (moves c).all (fun v => decide (v < p.n) && gs.all (fun x => flag k (p.delta x v))) &&
  mask (p.expand (bs ++ (moves c).map (p.delta g)) (p.expand (free c) [0])) ==
    mask (List.range p.n)

def Chosen (p : Pool) (gs l : List ℕ) (H : GP) (w : P) : Prop :=
  ∀ x : P, enc x ∈ l → MulAut.conj w x ∈ H ∧
    ∃ a ∈ gs, ∃ u ∈ p.V, x = u * readPerm a

variable {p : Pool} {H : GP} {k g c : ℕ} {gs bs l : List ℕ} {w : P}

lemma Lifts.drop (h : p.Lifts (g::gs) H) : p.Lifts gs H :=
  ⟨h.good,List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp h.legal a (List.mem_cons_of_mem _ ha)),
    le_trans (span_le fun _ hx => gen_mem (List.mem_cons_of_mem _ hx)) h.normal,
    fun _ hq => h.hits _ (List.mem_cons_of_mem _ hq)⟩

lemma Lifts.gen (h : p.Lifts gs H) (hg : g ∈ gs) :
    Twelve.legal g = true ∧ readPerm g ∈ normalizer (p.V : Set P) := by
  have hl := List.all_eq_true.mp h.legal _ hg
  exact ⟨hl,h.normal (read_mem hl hg)⟩

lemma change_lift (h : p.Lifts gs H) (hk : p.Kernel H k)
    (hw : w ∈ p.V) (hc : p.Chosen gs l H w) {v : ℕ} (hv : v < p.n)
    (hd : ∀ a ∈ gs, flag k (p.delta a v)) :
    p.Chosen gs l H (w * p.tr v) := by
  intro x hx
  obtain ⟨hm,hg⟩ := hc x hx
  refine ⟨?_,hg⟩
  obtain ⟨a,ha,u,hu,rfl⟩ := hg
  obtain ⟨hl,hn⟩ := h.gen ha
  obtain ⟨hb,he⟩ := (hk _).mp (hd a ha)
  rw [map_mul MulAut.conj,MulAut.mul_apply,h.good.shift hl hn hv hu,map_mul,
    h.good.fixed (h.good.mem hb) hw]
  exact H.mul_mem he hm

lemma at_lift (h : p.Lifts gs H) (hg : g ∈ gs) (hw : w ∈ p.V) :
    ∃ i < p.n, MulAut.conj w (p.tr i * readPerm g) ∈ H := by
  obtain ⟨v,hv,rfl⟩ := h.good.repr hw
  obtain ⟨hl,hn⟩ := h.gen hg
  obtain ⟨u,hu,he⟩ := h.hits _ hg
  have hd := h.good.mem (h.good.delta_ok hl hn hv).1
  have hr := p.V.mul_mem (p.V.inv_mem hd) hu
  obtain ⟨i,hi,hi'⟩ := h.good.repr hr
  refine ⟨i,hi,?_⟩
  rw [hi',h.good.shift hl hn hv hr,← mul_assoc, mul_inv_cancel_left]
  exact he

lemma shifts_sound (h : p.Lifts (g::gs) H) (hk : p.Kernel H k)
    (hb : ∀ b ∈ bs, flag k b) (hs : p.shifts k bs gs g c)
    (hw : w ∈ p.V) (hc : p.Chosen gs l H w) :
    ∃ z ∈ p.V, p.Chosen gs l H z ∧ ∃ u ∈ p.V,
      MulAut.conj z (u * readPerm g) ∈ H ∧ enc (u * readPerm g) ∈ p.options k g c := by
  simp only [shifts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨hl,hn⟩ := h.gen List.mem_cons_self
  let ans := ∃ z ∈ p.V, p.Chosen gs l H z ∧ ∃ u ∈ p.V,
      MulAut.conj z (u * readPerm g) ∈ H ∧ enc (u * readPerm g) ∈ p.options k g c
  let ok := fun (i : ℕ) => i < p.n ∧ ∀ z ∈ p.V, p.Chosen gs l H z →
    MulAut.conj z (p.tr i * readPerm g) ∈ H → ans
  obtain ⟨i,hi,hiH⟩ := at_lift h List.mem_cons_self hw
  have hf := (flag_mask _ i).mpr (List.mem_range.mpr hi)
  rw [← hs.2,flag_mask] at hf
  suffices ∀ j ∈ p.expand (bs ++ (moves c).map (p.delta g)) (p.expand (free c) [0]), ok j from
    (this i hf).2 w hw hc hiH
  apply expand_ind
  · intro j hj
    have hbnd : ∀ x ∈ p.expand (free c) [0], x < p.n := by
      apply expand_ind
      · simpa using h.good.pos
      · exact fun b hb i hi => h.good.bound b (hs.1.1 b hb) i hi
    have hj' := hbnd _ hj
    refine ⟨hj',fun z hz hc hjH => ⟨z,hz,hc,p.tr j,h.good.mem hj',hjH,?_⟩⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨j,hj,?_⟩,?_⟩
    · rw [← times_enc,h.good.enc_tr hj',enc_read hl]
    · let J := H.comap (MulAut.conj z).toMonoidHom
      have hk' : p.Kernel J k := by
        intro x
        rw [hk x]
        by_cases hx : x < p.n
        · change _ ↔ _ ∧ MulAut.conj z (p.tr x) ∈ H
          rw [h.good.fixed (h.good.mem hx) hz]
        · simp [hx]
      rw [raise_enc]
      exact not_rejected h.good hk' ⟨_,J.pow_mem (show p.tr j * readPerm g ∈ J from hjH) _,rfl⟩
  · intro b hmem j hj
    rcases List.mem_append.mp hmem with hm|hm
    · obtain ⟨hl',hbH⟩ := (hk _).mp (hb b hm)
      refine ⟨h.good.bound _ hl' _ hj.1,fun z hz hc hh => hj.2 z hz hc ?_⟩
      rw [h.good.prod _ hl' _ hj.1,mul_assoc,map_mul,h.good.fixed (h.good.mem hl') hz] at hh
      simpa using H.mul_mem (H.inv_mem hbH) hh
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hv',hd⟩ := hs.1.2 v hv
      have hm := (h.good.delta_ok hl hn hv').1
      refine ⟨h.good.bound _ hm _ hj.1,fun z hz hc hh => hj.2 (z*p.tr v)
        (p.V.mul_mem hz (h.good.mem hv')) (change_lift h.drop hk hz hc hv' hd) ?_⟩
      rw [map_mul MulAut.conj,MulAut.mul_apply,h.good.shift hl hn hv' (h.good.mem hj.1)]
      rwa [h.good.prod _ hm _ hj.1,mul_assoc] at hh

end Twelve.Pool

namespace Twelve

open Equiv Subgroup

lemma span_mono {l l' : List ℕ} (h : l ⊆ l') : span l ≤ span l' :=
  span_le (fun _ hg => gen_mem (h hg))

lemma span_append (l l' : List ℕ) : span (l++l') = span l ⊔ span l' := by
  apply le_antisymm
  · apply span_le
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => mem_sup_left (gen_mem h))
      (fun h => mem_sup_right (gen_mem h))
  · exact sup_le (span_mono (by simp)) (span_mono (by simp))

def evalWord (l : List ℕ) : List ℕ → ℕ
  | [] => eid
  | i::is => times (nth l i) (evalWord l is)

lemma word_known {H : GP} {l : List ℕ} (h : ∀ x ∈ l, Known H x) (is : List ℕ) :
    Known H (evalWord l is) := by
  induction is with
  | nil => exact known_id H
  | cons i is ih =>
    obtain ⟨x,hx,he⟩ := known_nth h i
    obtain ⟨y,hy,he'⟩ := ih
    exact ⟨x*y,H.mul_mem hx hy,by rw [evalWord,← he,← he',times_enc]⟩

namespace Pool

def allShifts (p : Pool) (k : ℕ) (bs : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | g::gs,c::cs => p.shifts k bs gs g c && p.allShifts k bs gs cs
  | _::_,[] => false

def tuples (p : Pool) (k : ℕ) : List ℕ → List ℕ → List (List ℕ)
  | [],_ => [[]]
  | g::gs,c::cs =>
    (p.options k g c).flatMap (fun a => (p.tuples k gs cs).map (a :: ·))
  | _::_,[] => []

def strikes (p : Pool) (k : ℕ) (l : List ℕ) (r : ℕ) : Bool :=
  if r % 32 = 0 then false else p.rejects k (evalWord l (unpack 3 (r % 32) (r >>> 5)))

def prune (p : Pool) (k : ℕ) : List (List ℕ) → ℕ → List (List ℕ)
  | [],_ => []
  | l::ls,r =>
    let tail := p.prune k ls (r >>> (5+3*(r%32)))
    if p.strikes k l r then tail else l::tail

variable {p : Pool} {gs bs cs l : List ℕ} {k : ℕ} {H : GP}

lemma tuple_exists (h : p.Lifts gs H) (hk : p.Kernel H k)
    (hb : ∀ b ∈ bs, flag k b) (hc : p.allShifts k bs gs cs) :
    ∃ w ∈ p.V, ∃ l ∈ p.tuples k gs cs, p.Chosen gs l H w ∧
      (∀ g ∈ gs, ∃ u ∈ p.V, u * readPerm g ∈ span l) ∧
      (∀ a ∈ l, ∃ x : P, enc x = a) := by
  induction gs generalizing cs with
  | nil =>
    exact ⟨1,one_mem _,[],List.mem_cons_self,by simp [Chosen]⟩
  | cons g gs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [allShifts,Bool.and_eq_true] at hc
      obtain ⟨w,hw,l,hl,hh,hq,he⟩ := ih h.drop hc.2
      obtain ⟨z,hz,hd,u,hu,hm,ho⟩ := shifts_sound h hk hb hc.1 hw hh
      refine ⟨z,hz,_,List.mem_flatMap.mpr ⟨_,ho,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx|hx
        · rw [enc_inj hx]
          exact ⟨hm,g,List.mem_cons_self,u,hu,rfl⟩
        · obtain ⟨hm,a,ha,t,ht,e⟩ := hd x hx
          exact ⟨hm,a,List.mem_cons_of_mem _ ha,t,ht,e⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨u,hu,gen_mem List.mem_cons_self⟩
        · obtain ⟨t,ht,he⟩ := hq _ ha
          exact ⟨t,ht,span_mono (fun _ hx => List.mem_cons_of_mem _ hx) he⟩
      · intro a ha
        rcases List.mem_cons.mp ha with ha|ha
        · exact ⟨u * readPerm g,ha.symm⟩
        · exact he a ha

lemma survive (hp : p.Good) (hk : p.Kernel H k) {ls : List (List ℕ)} (h : l ∈ ls)
    (hm : ∀ a ∈ l, Known H a) (r : ℕ) : l ∈ p.prune k ls r := by
  induction ls generalizing r with
  | nil => contradiction
  | cons t ts ih =>
    rw [prune]
    rcases List.mem_cons.mp h with rfl|h
    · have he : p.strikes k l r = false := by
        unfold strikes
        split
        · rfl
        · rw [← Bool.not_eq_true']; exact not_rejected hp hk (word_known hm _)
      simp [he]
    · split
      · exact ih h _
      · exact List.mem_cons_of_mem _ (ih h _)

/-- A list hitting every quotient generator, together with a basis of
the kernel, generates the whole group. -/
lemma generate (h : p.Lifts gs H) (hb : span (bs.map p.code) = p.V ⊓ H)
    (hm : H ≤ p.V ⊔ span gs) (hl : span l ≤ H)
    (hq : ∀ g ∈ gs, ∃ u ∈ p.V, u * readPerm g ∈ span l) :
    span (bs.map p.code ++ l) = H := by
  rw [span_append,hb]
  have hsub : span gs ≤ p.V ⊔ span l := by
    apply span_le
    intro g hg
    obtain ⟨u,hu,he⟩ := hq _ hg
    rw [read_enc] at he
    simpa using (p.V ⊔ span l : GP).mul_mem (mem_sup_left (p.V.inv_mem hu)) (mem_sup_right he)
  have hn : span l ≤ normalizer (p.V : Set P) :=
    hl.trans (hm.trans (sup_le le_normalizer h.normal))
  refine le_antisymm (sup_le inf_le_right hl) ?_
  intro x hx
  have hfull : H ≤ p.V ⊔ span l := hm.trans (sup_le le_sup_left hsub)
  obtain ⟨u,hu,z,hz,rfl⟩ := Prim.factor_sup hn (hfull hx)
  have huH : u ∈ H := by simpa using H.mul_mem hx (H.inv_mem (hl hz))
  exact (p.V ⊓ H ⊔ span l : GP).mul_mem (mem_sup_left ⟨hu,huH⟩) (mem_sup_right hz)

def packetOK (p : Pool) (k : ℕ) (gs : List ℕ) (c : ℕ × List ℕ × ℕ) :=
  p.basisOK k (vecs c.1) && p.allShifts k (vecs c.1) gs c.2.1

def packet (p : Pool) (k : ℕ) (gs : List ℕ) (c : ℕ × List ℕ × ℕ) :=
  (p.prune k (p.tuples k gs c.2.1) c.2.2).map (fun l => (vecs c.1).map p.code ++ l)

lemma packet_sound (h : p.Lifts gs H) (hk : p.Kernel H k)
    (hm : H ≤ p.V ⊔ span gs) {c : ℕ × List ℕ × ℕ} (hc : p.packetOK k gs c) :
    ∃ w ∈ p.V, ∃ t ∈ p.packet k gs c, H.map (MulAut.conj w) = span t := by
  simp only [packetOK,Bool.and_eq_true] at hc
  have hb := hc.1
  simp only [basisOK,Bool.and_eq_true,List.all_eq_true] at hb
  obtain ⟨w,hw,l,hl,hh,hq,he⟩ := tuple_exists h hk hb.1 hc.2
  let J := H.comap (MulAut.conj w).toMonoidHom
  have hk' : p.Kernel J k := by
    intro i
    rw [hk i]
    by_cases hi : i < p.n
    · change _ ↔ _ ∧ MulAut.conj w (p.tr i) ∈ H
      rw [h.good.fixed (h.good.mem hi) hw]
    · simp [hi]
  have hJ : J ≤ p.V ⊔ span gs := by
    intro x hx
    have he : w*x*w⁻¹ ∈ H := hx
    have hw' : w ∈ p.V ⊔ span gs := mem_sup_left hw
    let F := p.V ⊔ span gs
    simpa [mul_assoc] using F.mul_mem (F.inv_mem hw') (F.mul_mem (hm he) hw')
  have hL : span l ≤ J := span_le (fun x hx => (hh x hx).1)
  have hhits : p.Lifts gs J := ⟨h.good,h.legal,h.normal,fun a ha => by
    obtain ⟨u,hu,he⟩ := hq a ha
    exact ⟨u,hu,hL he⟩⟩
  have hlo : ∀ a ∈ l, Known J a := by
    intro a ha
    obtain ⟨x,rfl⟩ := he a ha
    exact ⟨x,hL (gen_mem ha),rfl⟩
  refine ⟨w⁻¹,p.V.inv_mem hw,_,List.mem_map.mpr ⟨l,survive h.good hk' hl hlo _,rfl⟩,?_⟩
  rw [generate hhits (basis_span h.good hk' hc.1) hJ hL hq]
  ext x
  change x ∈ H.map (MulAut.conj w⁻¹) ↔ MulAut.conj w x ∈ H
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa [MulAut.conj_apply,mul_assoc] using ha
  · intro hx
    exact ⟨_,hx,by simp [MulAut.conj_apply,mul_assoc]⟩

end Pool
end Twelve

namespace Twelve.Pool

open Equiv Subgroup

abbrev Data := ℕ × List ℕ × ℕ

structure Case where
  gs : List ℕ
  splits : List (ℕ × ℕ)
  lifts : List Data

def fitsAll (p : Pool) (gs : List ℕ) : List Marks → List Data → Bool
  | [],_ => true
  | m::ms,c::cs => p.complete m && p.packetOK m.1 gs c && p.fitsAll gs ms cs
  | _::_,[] => false

def collect (p : Pool) (gs : List ℕ) : List Marks → List Data → List (List ℕ)
  | m::ms,c::cs => p.packet m.1 gs c ++ p.collect gs ms cs
  | _,_ => []

def test (p : Pool) (q : Case) : Bool :=
  q.gs.all legal && p.fitsAll q.gs (p.scan q.gs q.splits) q.lifts

def results (p : Pool) (q : Case) : List (List ℕ) :=
  p.collect q.gs (p.scan q.gs q.splits) q.lifts

variable {p : Pool} {H : GP} {gs : List ℕ}

lemma test_sound {q : Case} (h : p.Lifts q.gs H) (hm : H ≤ p.V ⊔ span q.gs)
    (ht : p.test q) :
    ∃ w ∈ p.V, ∃ t ∈ p.results q, H.map (MulAut.conj w) = span t := by
  obtain ⟨m,hm',hf⟩ := scan_sound h q.splits
  suffices ∀ (ms : List Marks) (cs : List Data), m ∈ ms → p.fitsAll q.gs ms cs →
      ∃ w ∈ p.V, ∃ t ∈ p.collect q.gs ms cs, H.map (MulAut.conj w) = span t by
    simp only [test,Bool.and_eq_true] at ht
    exact this _ _ hm' ht.2
  intro ms
  induction ms with
  | nil => simp
  | cons a ms ih =>
    rintro (_|⟨c,cs⟩) he ha
    · contradiction
    simp only [fitsAll,Bool.and_eq_true] at ha
    rw [collect]
    rcases List.mem_cons.mp he with rfl|he
    · obtain ⟨w,hw,t,ht,he⟩ := packet_sound h (hf.kernel ha.1.1) hm ha.1.2
      exact ⟨w,hw,t,List.mem_append_left _ ht,he⟩
    · obtain ⟨w,hw,t,ht,he⟩ := ih cs he ha.2
      exact ⟨w,hw,t,List.mem_append_right _ ht,he⟩

end Twelve.Pool

namespace Twelve

open Equiv Subgroup

def Across (b : ℕ) (H : GP) : Prop :=
  ∀ i < b, ∃ g ∈ H, (g 0).val % b = i

def In (D H K : GP) := ∃ u ∈ D, H.map (MulAut.conj u) = K

def Has (D H : GP) (s : List (List ℕ)) := ∃ l ∈ s, In D H (span l)

def Supplies (D : GP) (b : ℕ) (s : List (List ℕ)) :=
  ∀ Q : GP, Q ≤ D → Across b Q → Has D Q s

variable {D E G H K : GP}

lemma In.rfl (D G : GP) : In D G G := by
  refine ⟨1,one_mem _,?_⟩
  ext x
  simp [mem_map]

lemma In.mono (h : In D G H) (l : D ≤ E) : In E G H := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,l hx,he⟩

lemma In.trans (h : In D G H) (h' : In D H K) : In D G K := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  refine ⟨v*u,D.mul_mem hv hu,?_⟩
  rw [map_map]
  congr 1

lemma In.related (h : In D G H) : Related G H := by
  obtain ⟨x,_,he⟩ := h
  exact ⟨x,he⟩

lemma Has.trans (h : In D G H) {s : List (List ℕ)} (h' : Has D H s) : Has D G s := by
  obtain ⟨l,hl,h'⟩ := h'
  exact ⟨l,hl,h.trans h'⟩

namespace Pool

variable {p : Pool} {qs : List Case}

structure Layer (p : Pool) (D E : GP) : Prop where
  good : p.Good
  vert : ∀ v ∈ p.V, ∀ x : X, (v x).val % p.b = x.val % p.b
  norm : D ≤ normalizer (p.V : Set P)
  join : p.V ⊔ D = E

lemma Layer.low (h : p.Layer D E) : D ≤ E := by rw [← h.join]; exact le_sup_right
lemma Layer.base (h : p.Layer D E) : p.V ≤ E := by rw [← h.join]; exact le_sup_left

lemma Layer.project (h : p.Layer D E) (hl : H ≤ E) (ht : Across p.b H) :
    ∃ Q : GP, Q ≤ D ∧ Across p.b Q ∧ p.V ⊔ H = p.V ⊔ Q := by
  let Q := D ⊓ (p.V ⊔ H)
  have split (g : P) (hg : g ∈ H) : ∃ v ∈ p.V, ∃ d ∈ Q, v*d = g := by
    obtain ⟨v,hv,d,hd,rfl⟩ := Prim.factor_sup h.norm (h.join.symm ▸ hl hg)
    have hd' : d ∈ p.V ⊔ H := by
      simpa using (p.V ⊔ H : GP).mul_mem (mem_sup_left (p.V.inv_mem hv)) (mem_sup_right hg)
    exact ⟨v,hv,d,⟨hd,hd'⟩,rfl⟩
  refine ⟨Q,inf_le_left,?_,le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left inf_le_right)⟩
  · intro i hi
    obtain ⟨g,hg,he⟩ := ht i hi
    obtain ⟨v,hv,d,hd,rfl⟩ := split g hg
    exact ⟨d,hd,(h.vert v hv (d 0)).symm.trans he⟩
  · intro x hx
    obtain ⟨v,hv,d,hd,rfl⟩ := split x hx
    exact (p.V ⊔ Q : GP).mul_mem (mem_sup_left hv) (mem_sup_right hd)

lemma Layer.push (h : p.Layer D E) (hl : H ≤ E) (ht : Across p.b H)
    (hs : Supplies D p.b (qs.map Case.gs)) :
    ∃ q ∈ qs, ∃ J : GP, In E H J ∧ span q.gs ≤ D ∧ p.V ⊔ J = p.V ⊔ span q.gs := by
  obtain ⟨Q,hQ,ha,he⟩ := h.project hl ht
  obtain ⟨l,hf,d,hd,hd'⟩ := hs Q hQ ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  have hn : p.V.map (MulAut.conj d) = p.V := mem_normalizer_iff_map_conj_eq.mp (h.norm hd)
  refine ⟨q,hq,_,⟨d,h.low hd,rfl⟩,?_,?_⟩
  · rw [← hd']
    rintro _ ⟨a,ha,rfl⟩
    exact D.mul_mem (D.mul_mem hd (hQ ha)) (D.inv_mem hd)
  · have hu := congrArg (fun F : GP => F.map (MulAut.conj d : P →* P)) he
    rw [Subgroup.map_sup,Subgroup.map_sup,hn,hd'] at hu
    exact hu

lemma Layer.run (h : p.Layer D E) (hl : H ≤ E) (ht : Across p.b H)
    (hs : Supplies D p.b (qs.map Case.gs))
    (hc : ∀ q ∈ qs, ∀ J, In E H J → J ≤ p.V ⊔ span q.gs → p.test q) :
    Has E H (qs.flatMap p.results) := by
  obtain ⟨q,hq,J,hj,hD,he⟩ := h.push hl ht hs
  have hJ : J ≤ p.V ⊔ span q.gs := by rw [← he]; exact le_sup_right
  have htest := hc q hq J hj hJ
  have hl' : q.gs.all legal := by
    simp only [test,Bool.and_eq_true] at htest
    exact htest.1
  have hn : J ≤ normalizer (p.V : Set P) :=
    hJ.trans (sup_le le_normalizer (hD.trans h.norm))
  have hits : p.Lifts q.gs J := by
    refine ⟨h.good,hl',hD.trans h.norm,?_⟩
    intro g hg
    have hm : readPerm g ∈ p.V ⊔ J := by
      rw [he]
      exact mem_sup_right (read_mem (List.all_eq_true.mp hl' _ hg) hg)
    obtain ⟨u,hu,x,hx,he'⟩ := Prim.factor_sup hn hm
    exact ⟨u⁻¹,p.V.inv_mem hu,by rw [← he',inv_mul_cancel_left]; exact hx⟩
  obtain ⟨w,hw,t,ht,he'⟩ := test_sound hits hJ htest
  exact ⟨t,List.mem_flatMap.mpr ⟨q,hq,ht⟩,hj.trans ⟨w,h.base hw,he'⟩⟩

end Pool
end Twelve

namespace Twelve

open Equiv Subgroup

/-! ## Changing generators and merging coincident classes

For each containment we give one word for each generator. Both containment
checks are carried out, so comparisons require no assumptions on group orders.
-/

def incl (u : ℕ) (t : List ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | g::gs,c =>
    let a := evalWord t (unpack 4 (c%64) (c>>>6))
    times u g == times a u && incl u t gs (c >>> (6+4*(c%64)))

def matchCode (guard : ℕ → Bool) (l t : List ℕ) (c : ℕ) : Bool :=
  let u := c % (2^48)
  let v := (c >>> 48) % (2^48)
  let w := c >>> 96
  legal u && legal v && guard u && times u v == eid &&
    t.all legal && l.all legal &&
    incl u t l (w >>> 12) && incl v l t (w >>> (12+w%4096))

variable {l t : List ℕ} {D : GP} {u : P} {c : ℕ}

lemma incl_sound (ht : t.all legal) (hi : incl (enc u) t l c) :
    (span l).map (MulAut.conj u) ≤ span t := by
  rw [map_le_iff_le_comap]
  apply span_le
  intro x hx
  change MulAut.conj u x ∈ span t
  induction l generalizing c with
  | nil => contradiction
  | cons a l ih =>
    simp only [incl,Bool.and_eq_true,beq_iff_eq] at hi
    rcases List.mem_cons.mp hx with rfl|he
    · have hw : ∀ b ∈ t, Known (span t) b := by
        intro b hb
        have hl := List.all_eq_true.mp ht b hb
        exact ⟨_,read_mem hl hb,enc_read hl⟩
      obtain ⟨y,hy,he⟩ := word_known hw (unpack 4 (c%64) (c>>>6))
      have hc := hi.1
      rw [← he,times_enc,times_enc] at hc
      rw [MulAut.conj_apply,enc_inj hc,mul_inv_cancel_right]
      exact hy
    · exact ih hi.2 he

lemma match_sound {guard : ℕ → Bool} (hg : ∀ x : P, guard (enc x) → x ∈ D)
    (h : matchCode guard l t c) : In D (span l) (span t) := by
  unfold matchCode at h
  generalize c % 2^48 = a at h
  generalize (c >>> 48) % 2^48 = b at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,hm⟩,he⟩,ht⟩,hs⟩,hx⟩,hy⟩ := h
  obtain ⟨u,rfl⟩ := legal_sound hl
  obtain ⟨v,rfl⟩ := legal_sound hr
  rw [times_enc,← enc_one] at he
  have huv := enc_inj he
  refine ⟨u,hg _ hm,le_antisymm (incl_sound ht hx) ?_⟩
  intro y hm
  have ha : MulAut.conj v y ∈ span l := incl_sound hs hy ⟨y,hm,rfl⟩
  refine ⟨_,ha,?_⟩
  change MulAut.conj u (MulAut.conj v y) = y
  rw [← MulAut.mul_apply,← map_mul,huv,map_one,MulAut.one_apply]

lemma sift_guard {z : Chain} (h : valid z) (x : P) (hs : sift z (enc x)) : x ∈ grp z := by
  obtain ⟨y,hy,he⟩ := (valid_sound h).subset _ (sift_sound hs)
  rwa [← enc_inj he]

end Twelve

namespace Twelve

open Subgroup Equiv

def Stable (H : GP) (c : X → ℕ) : Prop :=
  ∀ g ∈ H, ∀ x y, c x = c y → c (g x) = c (g y)

def count (c : X → ℕ) (x : X) := (Finset.univ.filter (fun y => c y = c x)).card

def Dense (n : ℕ) (H : GP) := ∀ x y : X, x.val < n → y.val < n → ∃ g ∈ H, g x = y

def Clear (n k : ℕ) (H : GP) : Prop :=
  Dense n H ∧ ∀ c : X → ℕ, Stable H c → ∀ x, 1 < count c x → k ≤ count c x

def RangeOK (n : ℕ) (D : GP) :=
  ∀ u ∈ D, ∀ x : X, x.val < n → (u x).val < n

lemma entire : RangeOK 12 ⊤ := fun _ _ _ _ => Fin.isLt _

lemma Clear.map {n k : ℕ} {H D : GP} (hc : Clear n k H) (hd : RangeOK n D)
    {J : GP} (h : In D H J) : Clear n k J := by
  obtain ⟨u,hu,rfl⟩ := h
  constructor
  · intro x y hx hy
    obtain ⟨g,hg,he⟩ := hc.1 _ _ (hd _ (D.inv_mem hu) x hx) (hd _ (D.inv_mem hu) y hy)
    exact ⟨_,⟨g,hg,rfl⟩,by change u (g (u⁻¹ x)) = y; rw [he]; simp⟩
  · intro c hs x hx
    have h' : Stable H (c ∘ u) := by
      intro g hg a b he
      have ht := hs _ ⟨g,hg,rfl⟩ (u a) (u b) he
      change c ((MulAut.conj u g) (u a)) = c ((MulAut.conj u g) (u b)) at ht
      rwa [conj_pt,conj_pt] at ht
    have eq : count (c ∘ u) (u⁻¹ x) = count c x := by
      unfold count
      rw [← Finset.card_map u.toEmbedding]
      congr 1
      ext y
      obtain ⟨y,rfl⟩ := u.surjective y
      simp
    rw [← eq] at hx ⊢
    exact hc.2 _ h' _ hx

def box (a g : ℕ) := pts.all (fun i => flag a i == flag a (atD g i))
def classes (a : ℕ) (x : X) := atD a x.val
def partition (a g : ℕ) :=
  pts.all (fun i => atD a (atD g i) == atD a (atD g (atD a i)))

def barred (n k : ℕ) (l : List ℕ) (t : ℕ) : Bool :=
  if t % 4 = 1 then
    let i := (t >>> 2) % 16
    let a := t >>> 6
    decide (0 < n ∧ i < n ∧ i < 12) && flag a 0 && !flag a i && l.all (box a)
  else
    let a := t >>> 2
    let z := count (classes a) 0
    decide (1 < z ∧ z < k) && l.all (partition a)

lemma barred_sound {n k t : ℕ} {l : List ℕ} {H : GP} (hb : barred n k l t)
    (hl : H ≤ span l) (hc : Clear n k H) : False := by
  unfold barred at hb
  split at hb
  · let a := t >>> 6
    let i := (t >>> 2) % 16
    simp only [box,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.all_eq_true,mem_pts,beq_iff_eq] at hb
    obtain ⟨⟨⟨⟨hn,h₁,h₂⟩,hz⟩,hi⟩,h⟩ := hb
    obtain ⟨g,hg,he⟩ := hc.1 0 (pt i) hn (by rw [val_pt h₂]; exact h₁)
    have hw : flag a (g 0).val = true := by
      refine span_induct (m := fun p => flag a (p 0).val = true) (hl hg) hz ?_
      intro p hp q hq
      have eq := h _ hp (q 0).val (q 0).isLt
      rw [img] at eq
      exact eq.symm.trans hq
    rw [he,val_pt h₂] at hw
    exact Bool.noConfusion (hw.symm.trans hi)
  · let a := t >>> 2
    simp only [partition,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_pts,
      beq_iff_eq] at hb
    have hs : Stable H (classes a) := by
      intro g hg
      refine span_induct (m := fun u => ∀ x y, classes a x = classes a y →
        classes a (u x) = classes a (u y)) (hl hg) (by exact fun _ _ h => h) ?_
      intro p hp q hq x y he
      have e := hq x y he
      have hx := hb.2 _ hp (q x).val (q x).isLt
      have hy := hb.2 _ hp (q y).val (q y).isLt
      rw [img] at hx hy
      exact hx.trans ((congrArg (fun i => atD a (atD (enc p) i)) e).trans hy.symm)
    exact (not_le_of_gt hb.1.2) (hc.2 _ hs 0 hb.1.1)

def keep : List (List ℕ) → List ℕ → List (List ℕ)
  | l::ls,r::rs => if r = 0 then l::keep ls rs else keep ls rs
  | _,_ => []

def checkOne (n k : ℕ) (guard : ℕ → Bool) (ts : List (List ℕ)) (l : List ℕ) (r : ℕ) :=
  if r % 2 = 1 then barred n k l r
  else match ts[((r >>> 1) % 512)-1]? with
    | some t => matchCode guard l t (r >>> 10)
    | none => false

def checkList (n k : ℕ) (guard : ℕ → Bool) (ts : List (List ℕ)) (ret : Bool) :
    List (List ℕ) → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | l::ls,r::rs =>
    ((ret && r == 0) || checkOne n k guard ts l r) && checkList n k guard ts ret ls rs

lemma reduce_list {n k : ℕ} {guard : ℕ → Bool} {D : GP} (hg : ∀ x, guard (enc x) → x ∈ D)
    {ret : Bool} {ts ls : List (List ℕ)} {rs : List ℕ}
    (ht : checkList n k guard ts ret ls rs)
    (hr : ret → keep ls rs ⊆ ts) {l : List ℕ} (hl : l ∈ ls) (hc : Clear n k (span l)) :
    Has D (span l) ts := by
  induction ls generalizing rs with
  | nil => contradiction
  | cons a ls ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [checkList,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ht
      rcases List.mem_cons.mp hl with rfl|hl
      · rcases ht.1 with ⟨he,rfl⟩|hm
        · exact ⟨l,hr he (by simp [keep]),In.rfl _ _⟩
        unfold checkOne at hm
        split at hm
        · exact (barred_sound hm le_rfl hc).elim
        split at hm
        · rename_i t he
          exact ⟨t,List.mem_of_getElem? he,match_sound hg hm⟩
        · contradiction
      · apply ih ht.2 _ hl
        intro h b hb
        apply hr h
        rw [keep]
        split
        · exact List.mem_cons_of_mem _ hb
        · exact hb

end Twelve

namespace Twelve

open Equiv Subgroup

theorem map_id (G : GP) : G.map (MulAut.conj (1 : P)) = G := by
  ext x
  simp [mem_map]

lemma contains {z : Chain} {l : List ℕ} (hv : valid z) (h : l.all (sift z)) :
    span l ≤ grp z := span_le (fun x hx => sift_guard hv x (List.all_eq_true.mp h _ hx))

lemma gens_legal {z : Chain} (h : valid z) : (gens z).all legal := by
  cases z with
  | nil => rfl
  | cons r t =>
    simp only [valid,Bool.and_eq_true] at h
    exact h.1.1.1.1.1.2

namespace Pool

def vertical (p : Pool) (v : ℕ) : Bool := pts.all (fun i => atD v i % p.b == i % p.b)

def basis (p : Pool) (bs : List ℕ) :=
  bs.all (fun i => decide (i < p.n)) && mask (p.expand bs [0]) == mask (List.range p.n)

lemma basis_ok {p : Pool} {bs : List ℕ} (hp : p.Good) (hb : p.basis bs) :
    span (bs.map p.code) = p.V ∧ (bs.map p.code).all legal := by
  have hk : p.Kernel ⊤ (mask (List.range p.n)) := by
    intro x
    simp [flag_mask]
  simp only [basis,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
  have hb' : p.basisOK (mask (List.range p.n)) bs := by
    simpa only [basisOK,Bool.and_eq_true,List.all_eq_true,flag_mask,List.mem_range,beq_iff_eq] using hb
  rw [basis_span hp hk hb',inf_of_le_left le_top]
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact hp.legal _ (hb.1 _ hi)

def normalized (p : Pool) (g : ℕ) : Bool :=
  (List.range p.n).all (fun i =>
    let j := p.act g i
    decide (j < p.n) && times g (p.code i) == times (p.code j) g)

lemma norm_ok {p : Pool} (hp : p.Good) {x : P} (h : p.normalized (enc x)) :
    x ∈ normalizer (p.V : Set P) := by
  rw [mem_normalizer_iff_map_conj_eq]
  apply eq_of_le_of_card_ge
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := hp.repr hu
    simp only [normalized,List.all_eq_true,List.mem_range,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq] at h
    specialize h i hi
    have he := h.2
    rw [← hp.enc_tr hi,← hp.enc_tr h.1,times_enc,times_enc] at he
    change x * p.tr i * x⁻¹ ∈ p.V
    rw [enc_inj he,mul_inv_cancel_right]
    exact hp.mem h.1
  · rw [card_map_of_injective (MulAut.conj x).injective]

def layerTest (p : Pool) (d z : Chain) (bs : List ℕ) (w : ℕ) : Bool :=
  p.basis bs && (List.range p.n).all (fun i => p.vertical (p.code i)) &&
  (gens d).all p.normalized && (bs.map p.code ++ gens d).all (sift z) &&
  incl eid (bs.map p.code ++ gens d) (gens z) w

lemma layer_sound {p : Pool} {d z : Chain} {bs : List ℕ} {w : ℕ}
    (hp : p.Good) (hd : valid d) (hz : valid z) (h : p.layerTest d z bs w) :
    p.Layer (grp d) (grp z) := by
  simp only [layerTest,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb,hv⟩,hn⟩,hs⟩,he⟩ := h
  obtain ⟨hb,hleg⟩ := basis_ok hp hb
  refine ⟨hp,?_,?_,?_⟩
  · intro x hx y
    obtain ⟨i,hi,rfl⟩ := hp.repr hx
    simp only [vertical,List.all_eq_true,List.mem_range,mem_pts,beq_iff_eq] at hv
    specialize hv i hi y.val y.isLt
    rwa [← hp.enc_tr hi,img] at hv
  · exact span_le fun x hx => norm_ok hp (List.all_eq_true.mp hn _ hx)
  · have hl := contains hz hs
    rw [span_append,hb] at hl
    refine le_antisymm hl ?_
    have ha : (bs.map p.code ++ gens d).all legal := by rw [List.all_append,hleg,gens_legal hd]; rfl
    have ht := incl_sound (u := 1) ha he
    rw [map_id,span_append,hb] at ht
    exact ht

end Pool
end Twelve

namespace Twelve

open Subgroup Equiv Pool

structure Book where
  qs : List Case
  skips : List ℕ
  tags : List ℕ

def Book.lower (a : Book) := a.qs.map Case.gs
def Book.raw (a : Book) (p : Pool) := a.qs.flatMap p.results
def Book.reps (a : Book) (p : Pool) := keep (a.raw p) a.tags

def precheck (p : Pool) (bs : List ℕ) (n k : ℕ) : List Case → List ℕ → Bool
  | [],_ => true
  | q::qs,ls =>
    (p.test q || barred n k (bs.map p.code ++ q.gs) (ls.headD 0)) &&
      precheck p bs n k qs ls.tail

variable {p : Pool} {D E M : GP} {a : Book} {k n : ℕ} {bs : List ℕ}

lemma screened {qs : List Case} {ls : List ℕ} (hb : span (bs.map p.code) = p.V)
    (h : precheck p bs n k qs ls) {q : Case} (hq : q ∈ qs) {J : GP}
    (hj : J ≤ p.V ⊔ span q.gs) (hc : Clear n k J) : p.test q := by
  induction qs generalizing ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [precheck,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h.1.resolve_right fun ht => barred_sound ht (by rw [span_append,hb]; exact hj) hc
    · exact ih h.2 hq

def Book.checked (a : Book) (p : Pool) (bs : List ℕ) (n k : ℕ) :=
  p.basis bs && precheck p bs n k a.qs a.skips

lemma stage {ts : List (List ℕ)} {guard : ℕ → Bool} {ret : Bool}
    (hw : p.Layer D E) (hs : Supplies D p.b a.lower)
    (hp : a.checked p bs n k) (hE : E ≤ M)
    (hm : RangeOK n M) (hg : ∀ u, guard (enc u) → u ∈ M)
    (h : checkList n k guard ts ret (a.raw p) a.tags)
    (hr : ret → a.reps p ⊆ ts)
    (H : GP) (hl : H ≤ E) (ht : Across p.b H) (hc : Clear n k H) : Has M H ts := by
  simp only [Book.checked,Bool.and_eq_true] at hp
  have hb := (basis_ok hw.good hp.1).1
  obtain ⟨l,hl',he⟩ := hw.run (qs := a.qs) hl ht hs (fun _ hq _ hi hj =>
    screened hb hp.2 hq hj (hc.map hm (hi.mono hE)))
  exact Has.trans (he.mono hE)
    (reduce_list hg h hr hl' (hc.map hm (he.mono hE)))

lemma middle {z : Chain} {b : Book} (hw : p.Layer D (grp z))
    (hs : Supplies D p.b a.lower) (hz : valid z) (hp : a.checked p bs 0 0)
    (ht : checkList 0 0 (sift z) b.lower false (a.raw p) a.tags) :
    Supplies (grp z) p.b b.lower := by
  intro H hl hh
  exact stage hw hs hp le_rfl (fun _ _ _ h => False.elim (Nat.not_lt_zero _ h))
    (sift_guard hz) ht (by simp) H hl hh
    ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ _ => Nat.zero_le _⟩

theorem lastStage (hw : p.Layer D E) (hs : Supplies D p.b a.lower)
    (hp : a.checked p bs 12 k)
    (ht : checkList 12 k (fun _ => true) (a.reps p) true (a.raw p) a.tags)
    (H : GP) (hl : H ≤ E) (ha : Across p.b H) (hc : Clear 12 k H) :
    Has ⊤ H (a.reps p) :=
  stage hw hs hp le_top entire (fun _ _ => mem_top _) ht (fun _ => List.Subset.refl _) H hl ha hc

end Twelve

namespace Twelve
open Pool
def z13d12 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201],0x2,0x10⟩,⟨1,[0xab9786453120],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz13d12 : valid z13d12 = true := by decide +kernel

def z23d12 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201,0xba9876540213],0x121010005,0x121010⟩,⟨1,[0xab9786453120,0xba9876243510],0x1003,0x10⟩,⟨2,[0xba9876243510],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz23d12 : valid z23d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer2312 : p23d12.Layer (grp z13d12) (grp z23d12) :=
  layer_sound (bs := [1,2,4]) (w := 1311937) p23d12_good validz13d12 validz23d12 (by decide +kernel)

def z33d12 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201,0xba9876540213,0xba9870543216],0x122320202010108,0x525232222010⟩,⟨1,[0xab9786453120,0xba9876243510,0xba9276543810,0xba9873546210],0x11210105,0x212030020010⟩,⟨2,[0xba9876243510,0xba9276543810,0xba9873546210,0xba9846573210],0x112,0x30020⟩,⟨3,[0xba9873546210,0xba9846573210,0xba9576843210],0x1,0x20010⟩,⟨4,[0xba9846573210,0xba9576843210],0x1,0x10⟩,⟨5,[0xba9576843210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz33d12 : valid z33d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer3312 : p33d12.Layer (grp z23d12) (grp z33d12) :=
  layer_sound (bs := [1,3,9]) (w := 5500042478785) p33d12_good validz23d12 validz33d12 (by decide +kernel)

def z43d12 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201,0xba9876540213,0xba9870543216,0xba0876543219],0x12233430303030202020b,0x727828343333323010⟩,⟨1,[0xab9786453120,0xba9876243510,0xba9276543810,0x2a9876543b10,0xba9873546210,0xba3876549210],0x112232020207,0x313414050040030020010⟩,⟨2,[0xba9876243510,0xba9276543810,0x2a9876543b10,0xba9873546210,0xba3876549210,0xba9846573210,0xb498765a3210],0x11223,0x101060050040030⟩,⟨3,[0xba9873546210,0xba3876549210,0xba9846573210,0xb498765a3210,0xba9576843210,0x5a9876b43210],0x112,0x50040030020⟩,⟨4,[0xba9846573210,0xb498765a3210,0xba9576843210,0x5a9876b43210,0xba6879543210],0x112,0x40030020⟩,⟨5,[0xba9576843210,0x5a9876b43210,0xba6879543210,0xb798a6543210],0x112,0x30020⟩,⟨6,[0xba6879543210,0xb798a6543210,0x8a9b76543210],0x1,0x20010⟩,⟨7,[0xb798a6543210,0x8a9b76543210],0x1,0x10⟩,⟨8,[0x8a9b76543210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz43d12 : valid z43d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer4312 : p43d12.Layer (grp z33d12) (grp z43d12) :=
  layer_sound (bs := [1,2,4,8,16,32]) (w := 0x2246049060170581) p43d12_good validz33d12 validz43d12 (by decide +kernel)

def z14d12 : Chain := [⟨0,[0x8ba947650321,0xba8976453201],0x3,0x111312⟩,⟨1,[0xa9b865742130,0xab9867542310],0x2,0x11⟩,⟨2,[0xab9867542310],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz14d12 : valid z14d12 = true := by decide +kernel

def z24d12 : Chain := [⟨0,[0x8ba947650321,0xba8976453201,0xba9876503214],0x1210101010007,0x111323513⟩,⟨1,[0xa9b865742130,0xba9836547210,0xab9867542310],0x1100005,0x20010⟩,⟨2,[0xba9836547210,0xab9867542310],0x100013,0x0⟩,⟨3,[0xba9836547210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz24d12 : valid z24d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer2412 : p24d12.Layer (grp z14d12) (grp z24d12) :=
  layer_sound (bs := [1,2,4,8]) (w := 1377537) p24d12_good validz14d12 validz24d12 (by decide +kernel)

def z34d12 : Chain := [⟨0,[0x8ba947650321,0xba8976453201,0xba9876503214,0xba9076543218],0x12232020202020201010b,0x212828535525815⟩,⟨1,[0xa9b865742130,0xba9836547210,0x3a987654b210,0xba9476583210,0xab9867542310],0x1122101010108,0x414040030020010⟩,⟨2,[0xba9836547210,0x3a987654b210,0xba9476583210,0xab9867542310,0xba5876943210],0x3001113135,0x202040020010000⟩,⟨3,[0xba9836547210,0x3a987654b210,0xba9476583210,0xba5876943210,0xb6987a543210],0x112,0x40030020⟩,⟨4,[0xba9476583210,0xba5876943210,0xb6987a543210,0x7a98b6543210],0x1,0x30020010⟩,⟨5,[0xba5876943210,0xb6987a543210,0x7a98b6543210],0x1,0x20010⟩,⟨6,[0xb6987a543210,0x7a98b6543210],0x1,0x10⟩,⟨7,[0x7a98b6543210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz34d12 : valid z34d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer3412 : p34d12.Layer (grp z24d12) (grp z34d12) :=
  layer_sound (bs := [1,3,9,27]) (w := 6599621281025) p34d12_good validz24d12 validz34d12 (by decide +kernel)

def z16d12 : Chain := [⟨0,[0x6ba987054321,0xba9867543201],0x5,0x313514⟩,⟨1,[0xa987b6432150,0xab9876453210],0x4,0x312414⟩,⟨2,[0xab9876453210,0x8ba976254310],0x101003,0x202303⟩,⟨3,[0xab9876453210,0xb9a876534210],0x1002,0x10⟩,⟨4,[0xab9876453210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz16d12 : valid z16d12 = true := by decide +kernel

def z26d12 : Chain := [⟨0,[0x6ba987054321,0xba9867543201,0xba9870543216],0x12101010101010101000b,0x515727917⟩,⟨1,[0xa987b6432150,0x5a9876b43210,0xab9876453210],0x111010101000009,0x624020010⟩,⟨2,[0x5a9876b43210,0xab9876453210,0x8ba976254310],0x20201000112027,0x616010000⟩,⟨3,[0x5a9876b43210,0xab9876453210,0xb9a876534210],0x2010001025,0x10000⟩,⟨4,[0x5a9876b43210,0xab9876453210],0x100013,0x0⟩,⟨5,[0x5a9876b43210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz26d12 : valid z26d12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer2612 : p26d12.Layer (grp z16d12) (grp z26d12) :=
  layer_sound (bs := [1,2,4,8,16,32]) (w := 1508737) p26d12_good validz16d12 validz26d12 (by decide +kernel)

def z14d4 : Chain := [⟨0,[0x8ba947650321,0xba8976453201],0x3,0x111312⟩,⟨1,[0xa9b865742130,0xab9867542310],0x2,0x11⟩,⟨2,[0xab9867542310],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz14d4 : valid z14d4 = true := by decide +kernel

def z12d4 : Chain := [⟨0,[0xab8967452301],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz12d4 : valid z12d4 = true := by decide +kernel

def z22d4 : Chain := [⟨0,[0xab8967452301,0xb89a74563012],0x11003,0x10⟩,⟨1,[0x9ab856741230],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz22d4 : valid z22d4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer224 : p22d4.Layer (grp z12d4) (grp z22d4) :=
  layer_sound (bs := [1,2]) (w := 1153) p22d4_good validz12d4 validz22d4 (by decide +kernel)

def z16d6 : Chain := [⟨0,[0x6ba987054321,0xba9867543201],0x5,0x313514⟩,⟨1,[0xa987b6432150,0xab9876453210],0x4,0x312414⟩,⟨2,[0xab9876453210,0x8ba976254310],0x101003,0x202303⟩,⟨3,[0xab9876453210,0xb9a876534210],0x1002,0x10⟩,⟨4,[0xab9876453210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz16d6 : valid z16d6 = true := by decide +kernel

def z12d6 : Chain := [⟨0,[0xab8967452301],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz12d6 : valid z12d6 = true := by decide +kernel

def z22d6 : Chain := [⟨0,[0xab8967452301,0xba9678543012],0x11003,0x10⟩,⟨1,[0xba7896541230],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz22d6 : valid z22d6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer226 : p22d6.Layer (grp z12d6) (grp z22d6) :=
  layer_sound (bs := [1,2]) (w := 1153) p22d6_good validz12d6 validz22d6 (by decide +kernel)

def z32d6 : Chain := [⟨0,[0xab8967452301,0xba9678543012,0xb6987a503214],0x112210105,0x212020010⟩,⟨1,[0xba7896541230,0x7a98b6143250,0xb89a76523410],0x112,0x20⟩,⟨2,[0xb89a76523410,0x9ab876345210],0x1,0x10⟩,⟨3,[0x9ab876345210],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz32d6 : valid z32d6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer326 : p32d6.Layer (grp z22d6) (grp z32d6) :=
  layer_sound (bs := [1,3]) (w := 3223520385) p32d6_good validz22d6 validz32d6 (by decide +kernel)

def z13d6 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201],0x2,0x10⟩,⟨1,[0xab9786453120],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz13d6 : valid z13d6 = true := by decide +kernel

def z23d6 : Chain := [⟨0,[0x9ba687354021,0xb9a867534201,0xba6879540213],0x121010005,0x121010⟩,⟨1,[0xab9786453120,0x8a9b76243510],0x1003,0x10⟩,⟨2,[0x8a9b76243510],0x1,0x0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem validz23d6 : valid z23d6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem layer236 : p23d6.Layer (grp z13d6) (grp z23d6) :=
  layer_sound (bs := [1,2,4]) (w := 1311937) p23d6_good validz13d6 validz23d6 (by decide +kernel)

end Twelve

namespace Twelve
open Pool
def a2312 : Book := ⟨[
  ⟨[0x9ba687354021],[(7,1885438082),(50430211,32897),(16810241,0)],[(526347,[0],0),(5146,[1155],0),(57,[32928],0),(0,[18907299],0)]⟩,
  ⟨[0x9ba687354021,0x9ab678345012],[(7,1885438082),(50430211,32897),(18891009,0)],[(526347,[0,0],0),(5146,[1155,1152],0),(57,[278800,147602],532608),(0,[33718547,33718418],69810528384)]⟩],
  [],
  [0x13040101001000404104102ea61d950c842ea61d950c84002,0x481004040041040aaea61d950c842ea61d950c84004,0x1008000040000c0a2ea61d950c842ea61d950c84006,0x100402aea61d950c842ea61d950c84008,0x3400d08031101114040441110101020404440408101011102028aea61d950c842ea61d950c8400a,0xc822020c04004010011440404010110172ea61d950c842ea61d950c8400c,0x81304011040021010100e2ea61d950c842ea61d950c8400e,0x204840310404044101010180faea61d950c842ea61d950c84010,0x42104011008062ea61d950c842ea61d950c84012,0x411008411008062ea61d950c842ea61d950c84014]⟩

def a3312 : Book := ⟨[
  ⟨[0x9ba687354021,0xba9876540213],[(0x48100c02018281,807485954),(0x2340e040902581126438d,3785523714),(0x1084030052280f02c9301c87020584,0)],[(1182731,[0,0],0),(0,[19022243,151421074],0)]⟩,
  ⟨[0x9ba687354021,0xba9876510243],[(240789062030,3787669634),(2422647177613,4590862466),(0x48100c83018281,807485954),(0x10840308c0208a03c182600b04c584,0)],[(1182731,[0,0],0),(0,[50496659,153141410],285943387398336)]⟩,
  ⟨[0x9ba687021354],[(213133,2963472514),(90441754989544069,65665),(0x38170581904028e,0x101c282110860084),(72479978436100740,49281),(0x4060240200c281,0)],[(1182731,[0],0),(11306,[144],0),(105,[49312],0),(0,[18923696],0)]⟩,
  ⟨[0x9ba687354021],[(26,0x1a34346950a64084),(13,2963472514),(117784839,31028196507779),(84132101,65665),(285622545,4599316610),(134611208,2164359426),(235143438,44122228588803),(67305732,49281),(33652994,541081730),(16826625,0)],[(1182731,[0],0),(11306,[1152],0),(105,[147600],0),(0,[18923683],0)]⟩,
  ⟨[0x9ab678042315,0xb9a867504231],[(0x48120c02208281,807485954),(0x348d25c8e0689a26438d,3785523714),(0x108425405214142508c02088260584,0)],[(1182731,[0,0],0),(0,[50496658,153141412],0)]⟩,
  ⟨[0xa9b768132405,0xab9786453120],[(240788963726,3787669634),(223760204173,4590862466),(0x41224883018281,807485954),(0x108404c930289501c1803c14214584,0)],[(1182731,[0,0],0),(0,[19071139,50495890],0)]⟩,
  ⟨[0x9ab678045312,0x9ba687354021],[(0x48102402208281,807485954),(0x340e2381725c1124438d,3785523714),(0x100c230052140a03c8f02c8b020584,0)],[(1182731,[0,0],0),(0,[151422612,18923683],317279472525504)]⟩,
  ⟨[0xab9786120453,0x9ab678345012],[(213133,2963472514),(92414278918849157,65665),(0x388e2641604428e,0x101c282110860084),(74379971304489604,49281),(0x48120809048281,0)],[(1182731,[0,0],0),(11306,[144,1154],0),(105,[410002,147602],0),(0,[52593058,50495634],0)]⟩,
  ⟨[0x9ab678345012,0xb9a867534201],[(287719697,0x1122446910a40084),(136708360,35461408080003),(69402884,44119254679683),(237207822,70854086180995),(35684610,26423179886723),(18891009,0),(26,0x68d0d1a54283),(13,180865),(92414313209578117,0)],[(1182731,[0,0],0),(11306,[1154,1154],0),(105,[147986,147602],0),(0,[50496018,151158930],0)]⟩,
  ⟨[0xab9786120453,0x9ab678315042],[(229518,2692956290),(136446216,35460332241027),(69271812,49281),(0x348d2681005c28d,0x111a2c2900a30084),(92414279134921349,98433),(0x48120809048281,0)],[(1182731,[0,0],0),(10274,[1152,144],0),(113,[394498,147602],0),(0,[50496786,18923682],285943387398336)]⟩],
  [],
  [0x422010cc8844008110110012044440444404444e1108004405011001429aea61d950c842ea61d950c84002,0x4100441004052ea61d950c842ea61d950c84004,0x3340c4108410101001c004040600001044004510000111c24aea61d950c842ea61d950c84006,0x4100441004052ea61d950c842ea61d950c84008,0x13040100001001c00400007104162ea61d950c842ea61d950c8400a,0x2022108088851008040405010011410aea61d950c842ea61d950c8400c,0x44431010c040310010140b2ea61d950c842ea61d950c8400e,0x100402aea61d950c842ea61d950c84010,0x13040101001000404104102ea61d950c842ea61d950c84012,0x4810040440051040baea61d950c842ea61d950c84014,0x4810044400051040baea61d950c842ea61d950c84016,0x884830010c4000411080dae6a19d4d0806e6a19d4d080416,0x411008411100c072ea61d950c842ea61d950c84018,0x104010000c072ea61d950c842ea61d950c8401a,0x1100c0000000080000c0e26ad9e0d1404a6ad9e0d140481a,0x100402aea61d950c842ea61d950c8401c,0x34343211cd0d10c8080001000011011038400040000400044f1000100010001000404400400040004005001000100010001004054aea61d950c842ea61d950c8401e,0x4100441004052ea61d950c842ea61d950c84020,0x33403421d0c8440010001000103000440440400b00101000101030400040400040c0101000101003042aea61d950c842ea61d950c84022,0x4100441004052ea61d950c842ea61d950c84024,0x234320188c444000001100110304044044000004d10000111c00000000811000011c36aea61d950c842ea61d950c84026,0x4100441004052ea61d950c842ea61d950c84028,0x34131040c4411110101c4440040009110844000061000011825aea61d950c842ea61d950c8402a,0x8c80402080000040701000011c40000461000010020222ea61d950c842ea61d950c8402c,0x2108484840611101010204404040701011017aea61d950c842ea61d950c8402e,0x4100441004052ea61d950c842ea61d950c84030,0x43110150820000c4004050000104000044711000011c21aea61d950c842ea61d950c84032,0x2302100c22032100484050100c4084401021018182ea61d950c842ea61d950c84034,0x2100c4843101110440441101101812aea61d950c842ea61d950c84036,0x4100441004052ea61d950c842ea61d950c84038,0x130501004410200c408804620413aea61d950c842ea61d950c8403a,0xc13210c410100100400406010110152ea61d950c842ea61d950c8403c,0x812310c40404061040040046010110172ea61d950c842ea61d950c8403e,0xc4030230c4000400101004040007001001181b26e989cd50206a6c5a10d5c083e,0x48432008410200c011210100caea61d950c842ea61d950c84040,0x1048100441101010180caea61d950c842ea61d950c84042,0x20088483010101404040404090101011818a6e989cd50206a6c5a10d5c0842,0x4100441004052ea61d950c842ea61d950c84044]⟩

def a4312 : Book := ⟨[
  ⟨[0xa9b435102768,0xba9570243816],[(0x120420280030c010010401,1075937922),(0x152542a2a82729cbf0e8ba0789e0d4b50749d0dc1a2e42e2b8a625cbb2f41927cd15,7023657602),(0x521422288072f0320481c270342d0b8024890b0142509828c0b0348d0282403cd05,0)],[(8830587504654,[0,0],0),(0,[563502678868275,282577508499638],0x82082082184924100820389248201040710410410430924820104071041041043082082082180)]⟩,
  ⟨[0x9ba687354021,0xba9876540213],[],[]⟩,
  ⟨[0xba9243876510,0xa9b768105432],[(0x12048204090280b0220401,1075937922),(0x150e8ba094a50acab0689a0749d05c3f0d4b509ca70f8160bc1906c3d0b4390d8d15,7023657602),(0x52148a0449108ca30c8b20501324c3c084a12a0382e0b42b012270242900b238d05,0)],[(8830587504654,[0,0],0),(0,[282578809227942,70714497466563],0x4824121248241212482412120)]⟩,
  ⟨[0x9ba687354021,0xba9876510243],[],[]⟩,
  ⟨[0x9ba687021354,0xba9870546213],[(0x12040400c8302002030401,1075937922),(0x9505c9706499058b506c9b0749d2dcb9068a507c9f0ec3d2f4a90783a0fcad0f8d15,7023657602),(0x52141401c87244180181324cb107009224120ccb32840b0348d0283228c0f038d05,0)],[(8830587504654,[0,0],0),(0,[70720965182022,0x40404048080a3],2148008192)]⟩,
  ⟨[0x9ba084651327,0xba9570813246],[(0x152549b0b4392e4aa0fc415,7292125314),(0x120408220032800c0c0401,1075937922),(0x589607c9f098b70749d0d4bb0ac1a2683d094a52e8896,6757319298),(0x5214182600728c2c05094044312c49322c8a0cc210340e01809224380f00f288d05,0)],[(8830587504654,[0,0],0),(0,[0x8080b6010133,565151963152562],8935713546624)]⟩,
  ⟨[0xa9b435102768,0xba9876210543],[(353009941,5647958146),(0x26c1e0e4b929c29b,0x78da20a68083),(0x5088a22f0330a01403c405,65665),(0x1080a0230300200400c401,2149696258),(0x58960e8ba05cb70bc1a268260749d2ec3e2f8a92d4896,7831225090),(0x18860c8b201cb408c12248240709c2e00e238892c4886,0)],[(8830587504654,[0,0],0),(572663852,[147600,278802],139620057408),(43178,[4316004515,17217749282],0),(0,[282027718934707,0x4020134020132],139620057408)]⟩,
  ⟨[0x9ba687021354],[],[]⟩,
  ⟨[0x9ba687354021,0xba9870546213],[(0x12040400c8303002020401,1075937922),(0x9505c970749d058b507c9f064992dcbd078a506c9b2fcb929cad068bb2bca92acd15,7023657602),(0x52141401c872441c0181324cb10600d234122cca103c8f0248928c0e02c8b028d05,0)],[(8830587504654,[0,0],0),(0,[70720965182019,0x40404048080a3],0)]⟩,
  ⟨[0x9ba687354021,0xba9813570246],[(0x170749d2d41a0f8290ec417,7027916930),(0x162581907ca50f4bd2b8416,6757417090),(0x950789e0e4b906cb62b4415,7292125314),(0x120404210022080c020401,1075937922),(0x5214142500e238910709c0e0b802c12248312c4182d0ac0248904cb228486234d05,0)],[(8830587504654,[0,0],0),(0,[282578808997923,0x40410808080c3],0x8208310410620820c0)]⟩,
  ⟨[0x9ba087654321,0xba9813570246],[(0x120404210022080c020401,1075937922),(0x152541725c1e2781f27c1d2743b2ec1b0fcbf064992dc1a2bc3e0e4b929cab0e8d15,7023657602),(0x5214142500e2381324c1c270382e00b03c8f044912cc182b03c0248921ca30c8d05,0)],[(8830587504654,[0,0],0),(0,[282578808997920,0x40410808080c3],0x9040312080624100c4820189040312080624100c4820189040312080624100c4820189040312080624100c0)]⟩,
  ⟨[0x9ba021687354,0x9ba687354021],[(505905438,0x1e3678a9e0e6031b0a7c086),(2603303195,0x6ca9c0e6c3280a68085),(353354005,0x120e4c3150a50084),(0x721c382e09c248a3224407,30994373640323),(0x6218342d0982c89322c406,1621262466),(0x1725c3b2ec9d268af2a4417,0x74b9a0a58083),(0x16258372dc992e89f2ac416,0x64b250af0083),(0x52143c2f094288b3228405,65665),(0x12040c23084280b0208401,0)],[(8830587504654,[0,0],0),(572663852,[32928,263427],0),(556149812,[263427,32928],0),(589571132,[263424,32928],0x9040312080624100c0),(43178,[17247241731,2155905216],0x9040312080624100c0),(46298,[4316087200,4315971747],0x9040312080624100c0),(40178,[4316119843,4315971747],0),(0,[282578809162403,70714497466563],0x9040312080624100c0)]⟩,
  ⟨[0x9ba087654321],[(0x1606c2f0f4360682b0b4416,7025836162),(0x1505c1f0fc3e0e82a0a4415,6218383490),(0x7070330383808809090407,9678454914),(0x606023034340480b0b0406,4844585090),(0x1909c1d0dc1e0ec2e0e4419,7837876866),(0x50501303c3c0c80a0a0405,65665),(0x10101000c0c0c002020401,0)],[(8830587504654,[0],0),(0,[0x8080808080e0],0)]⟩,
  ⟨[0x9ba687354021],[],[]⟩,
  ⟨[0xa9b702438165,0xb9a261507834],[(0x1204b0230100100320c401,1075937922),(0x15254372dcbd0bcaf064990a42a2a8360fcba0682707c2d2b496094392b8b52ecd15,7023657602),(0x5214332cc0d2342c2b0180c4b103809224a2018bc044b203c8f090930500708cd05,0)],[(8830587504654,[0,0],0),(0,[565157609080230,563297854193860],0x20821041082084104208210410820841042082104108208410424024024061041082080)]⟩,
  ⟨[0x9ab678042315,0xb9a867504231],[],[]⟩,
  ⟨[0x9ab612345078,0xa9b462105738],[(0x10c0b000c042408c008401,1075937922),(0x152543d2f4390dc362d83b2ec9f0bcaf0941b05c1a268162783e2f81d274a9098d15,7023657602),(0x52143c2f0312c40721c06218332cc34270912b02124c142508f0288a0e00e238d05,0)],[(8830587504654,[0,0],0),(0,[0x40402018b8da4,70714497466563],0x402010124104108208208410080404900804049041042082082100)]⟩,
  ⟨[0xa9b768132405,0xab9786453120],[],[]⟩,
  ⟨[0x9ab348615072,0xa9b402738165],[(0x120410240302c002030401,1075937922),(0x152541a0ec2e0fcbf094b72b419264350781b26c262983e2f8aa2a49709cb60acd15,7023657602),(0x521418260b30388e228242909104809224870e0222881c08c0f25006218b10a0d05,0)],[(8830587504654,[0,0],0),(0,[282578809113900,70714497466563],0x2082104108208410420821041082080)]⟩,
  ⟨[0x9ab678045312,0x9ba687354021],[],[]⟩,
  ⟨[0xab9153486720,0xb9a567234801],[(0x1204820100828010230401,1075937922),(0x152542e2b825294390ecbb0a8aa0d416258170789e2e8ad2a4af0acab068372fcd15,7023657602),(0x5088a2024890e012248060500d23428084a12b0070600a0d02328c112900b04cd05,0)],[(8830587504654,[0,0],0),(0,[282578808636070,70720965083334],0x90480104824008241200410402080a24120041209002090480100)]⟩,
  ⟨[0xab9750183426,0xb9a831507264],[(0x152542729c1e0b43f0e4415,7292125314),(0x1204830300804004210401,1075937922),(0x58260b8ae0f8be0943a2e8350bcaf2682b0f4290ec896,6757319298),(0x52142328c0e034280c8b20ccb32700a22809224380489201c0f01814284312c4d05,0)],[(8830587504654,[0,0],0),(0,[70720965231430,0x40401018080a2],0x2010402006100820100308041008018402080400c20104020061008201003080410080180)]⟩,
  ⟨[0x9ab012345678,0x9ba687021354],[(355451157,5647958146),(0x26cb90d8b62b429b,0x78da20a68083),(0x5214bc0509423c110a0405,65665),(0x1204b0010840081020c401,2149696258),(0x58962bc1d2742b2ac252949a0ecbb2f8170f4bd0e8896,7831225090),(0x18862b01c2702328c870849222c982c80d23438290886,0)],[(8830587504654,[0,0],0),(572663852,[147602,278806],0),(43178,[17247241730,2155905216],0x9048312090624120c0),(0,[565157600381586,75868458221782],0x9048312090624120c0)]⟩,
  ⟨[0xab9786120453,0x9ab678345012],[],[]⟩,
  ⟨[0xb9a267834501,0x9ba084651327],[(0x1204840208804090208401,1075937922),(0x15254352d41b26ca50689a0f8270643a2e82f0ac1d274362a8ae07cb72ec2d2b4d15,7023657602),(0x85060980c8b208c282a00e2381c04892084a122c332cc3823c1425024288b124cd05,0)],[(8830587504654,[0,0],0),(0,[282578809146278,70714497466563],0x8241000510482000a2090400140)]⟩,
  ⟨[0xab9426183750,0xb9a804561237,0xab9156723480],[(0x1745cbb2bd35098294f8417,7027916930),(0x16259162e81f0f53d4ac416,6757417090),(0x152551546cad0fcbf0a8415,7292125314),(0x8102108440300308c210401,1075937922),(0x5215052c53102d0b084a10e00944c332cc8d0a1142440f23c0a428ac460a3448d05,0)],[(8830587504654,[0,0,0],0),(0,[282578809114402,0x40401018080a2,282578808603170],0x11451320820641040c8208188208310410620820c4104188208310410620820c4104188208310410620820c4104188208310410620820c41041904103228a2641040c8208188208310410620820c4104188208310410620820c4104188208310410620820c4104188208310410620820c4104190410320820645144c8208188208310410620820c4104188208310410620820c4104188208310410620820c4104188208310410620820c4104190410320820641040c0)]⟩,
  ⟨[0xab9786453120,0x9ba021687354],[(2502934805,5647958146),(0x6ca70e4b907829b,0x78da20a68083),(0x5214912f00f23c22228405,65665),(0x970ecbb2bc1a2a4a62d4417,7027916930),(0x960dcb727c3a2acae294416,8368029826),(0x810308c2c02020888240401,2149696258),(0x1886248342d00721c9c0c8930e0a32388b2b0a4284886,0)],[(8830587504654,[0,0],0),(572663852,[263424,32928],0x9048208512090410a2412082140),(43178,[17251320738,4315971747],0),(0,[282578809212322,70714497466563],0x9048208512090410a2412082140)]⟩,
  ⟨[0x9ab678345012,0xb9a867534201],[],[]⟩,
  ⟨[0x9ab678315042,0xab9786120453,0xba9870546213],[(0x14049000c832c002020401,1075937922),(0x11505c972d53505819464b74dd254741b068a749c1f2f53d4b5394a4bf4fc2f2bcd15,7023657602),(0x5215054440721d0704cb4048062c53106121291092cd33434a348c0b0280f038d05,0)],[(8830587504654,[0,0,0],0),(0,[282578809195042,282578808603170,0x40404048080a3],0x1144841041914480)]⟩,
  ⟨[0x9ba027381654,0x9ab678315042],[(0x150dcb907c2b2ac9a0b4415,7023689858),(0x120404040032200c080401,1075937922),(0x58960fcbf094a90ec362d81e064992f4270bc972a8896,6757319298),(0x5214342d0142c4070cc130e0b82240b22c0f070980f0282a02328c0d0840e0b0d05,0)],[(8830587504654,[0,0],0),(0,[0x8080b4444233,282027702124722],8935713546624)]⟩,
  ⟨[0xa9b705438162,0xab9780123456],[(0x1204202800302002040401,1075937922),(0x152542729c170ecbb074372dcbe0e4252943f2fc190a82b07c3d098a60689a0d4d15,7023657602),(0x52142328c130e00d0d0b40388e0840f06011244282a0312c486290072282c048d05,0)],[(8830587504654,[0,0],0),(0,[282579681214768,282577457971378],0x2002004100100208008010400400820020041001002080080100)]⟩,
  ⟨[0xab9786120453,0x9ab312048675,0xb9a867234501],[(524910879,0x1f347ca980e7c31a0a78086),(439206170,0x68a9a0e703280a6c085),(2500821269,0x120e4c3150a50084),(0x721d074492c0348d260407,30994373640323),(0x62190624c1c02489088406,1621229698),(0x5214914443c4f032250405,10739581058),(0x81404304c00421108280401,379649),(0x58964589745c1e478192642e4b81d2752726d2f2ec896,0)],[(8830587504654,[0,0,0],0),(589442092,[263426,147602,278802],71442624),(572924980,[263426,278930,147602],34087104),(556017724,[278802,263426,147602],71442624),(44202,[17213605778,17213604498,4315971746],0x11088310410620820c0),(46290,[17247241730,4316103330,4315971746],0x11088310410620820c0),(39162,[8623669906,8623670546,4315971746],0x11088322110644220c0),(0,[565157600382226,282578808636066,0x40080b40080b2],0x8208322110644220c4104191088310410620820c0)]⟩,
  ⟨[0x9ab678315042,0xab9780123456],[(0x162941f2e43b2fc29278416,8099577986),(0x9505cb506cbd0acbe0a8415,6218383490),(0x721cb40608d08cb2028407,9410019458),(0x6218a40481c2848903c406,4844552322),(0x192649d09cb6068ad0bc419,7032308354),(0x5214132c40b2f028238405,65665),(0x12049000cb00208c080401,0)],[(8830587504654,[0,0],0),(0,[282027777917234,282577457971378],0)]⟩,
  ⟨[0xab9786120453,0x9ab678315042],[],[]⟩],
  [0,595530912892995,0,595530912892995,0,0,0,595530912892995,0,0,0,0,0,595530912892995,0,595530912892995,0,595530912892995,0,595530912892995,0,0,0,595530912892995,0,0,0,595530912892995,0,0,0,0,0,595530912892995],
  [0,32741,0,32741,0,32741,0,32741,0,0,675484955099139,32741,0,32741,0,32741,0,32741,0,0,0x1015544108423200c81320955104504402104c422008152a6dcc90205966e8e0415d89016,0x15024408c022100c0110095024408c422008402104142e6a0c541c992e6a0c541c99016,675484955099139,675377236183107,675392331991107,32741,0,32741,0,32741,0,32741,0,32741,0,32741,0,32741,0,0,675484955099139,32741,0,32741,0,32741,0,0,675484955099139,32741,0,32741,0,32741,0,32741,0,0,0x1815650d95033008840300440260559436540cc42200840210418ae6a0054d099ee6a0054d099c38,0x119035650d15032108c803204c826450d59036540c402104c4220081aaa6dc090d45a26e8204d5189c38,675484941698115,675426629107779,675378385963011,32741,0,32741]⟩

def a2412 : Book := ⟨[
  ⟨[0x8ba947650321],[(15,44155491549315),(82053,1616969858),(120494178695,48620915228803),(51640467843,32897),(17213489537,0)],[(134744076,[0],0),(1184795,[1152],0),(10282,[147600],0),(121,[18907296],0),(0,[2424340660],0)]⟩,
  ⟨[0x98ba54761032,0xab8967452301],[(98438,0x243060a18185061c085),(2179205,2694905986),(15,3227746434),(122526318983,48620915327107),(49283,32897),(19346293121,0)],[(134744076,[0,0],0),(1184795,[1152,1152],0),(12314,[147602,525568],69810528384),(10282,[263424,147602],69810528384),(9266,[263426,147602],0),(121,[67372418,67272850],0),(0,[8623669650,8610971810],532608)]⟩,
  ⟨[0x9ab856741230,0x89ab45670123],[(15,44155491549315),(2179205,1616969858),(122526318983,48620915228803),(53737619843,32897),(2216339472769,0)],[(134744076,[0,0],0),(1184795,[1152,1152],0),(10282,[263424,147602],0),(121,[33718674,33718418],0),(0,[8623670034,4315971746],0x1041042082082100)]⟩,
  ⟨[0x9a8b56471203,0x8b9a47560312],[(15,3227746434),(122526335367,48620915228803),(19344261505,32897),(0xc8302489014283,0)],[(134744076,[0,0],0),(1184795,[1155,1155],0),(121,[67272979,18940067],0),(0,[17247158547,4316004515],33620160)]⟩,
  ⟨[0xb98a75463102,0x9ab856741230],[(15,3227746434),(2319500673415,48620915228803),(17249108353,32897),(0xc8301409030283,0)],[(134744076,[0,0],0),(1184795,[1155,1152],0),(121,[18940067,33718546],0),(0,[17200906403,8623669522],0x1041042082082100)]⟩],
  [],
  [0x501004040005001001400040510418aea61d950c842ea61d950c84002,0x13040101000140404006104132ea61d950c842ea61d950c84004,0x13040100010144040006104132ea61d950c842ea61d950c84006,0x4810040400051040baea61d950c842ea61d950c84008,0x4810044000051040baea61d950c842ea61d950c8400a,0x44031110c00031000c092ea61d950c842ea61d950c8400c,0x10401000010082ea61d950c842ea61d950c8400e,0x100402aea61d950c842ea61d950c84010,0x501504011044084051210c0803204172ea61d950c842ea61d950c84012,0x4413050100441302010813040faea61d950c842ea61d950c84014,0x30501004411010100404006000815aea61d950c842ea61d950c84016,0x4050c21044020008404040101001816aa6e195d084c26ea15d904c8016,0x3400d0020000c40004101000180404400081aaea25d914c806ea25d914c80416,0x321010840331088420100c84032010c112ea61d950c842ea61d950c84018,0x4813040110480032040c2ea61d950c842ea61d950c8401a,0x3100cc840420080803210880432100c112a26d915c804e2e691d580c4818,0x4c12100c410000c80032040e26e295d184c0aa2e591d480c41a,0x3100c84033200c08030100c80432100c122a62d951c840e2ea51d940c8418,0x104802320848032108812000c0f2a62d941c850e2ea51d840c941a,0x842100841200801100809aea61d950c842ea61d950c8401c,0x1048100441000808aea61d950c842ea61d950c8401e,0x2108810040421010100baea61d950c842ea61d950c84020,0x1048100441000808aea61d950c842ea61d950c84022,0x10481004411010100aaea25d914c806ea25d914c80420,0x1008842100804031010100daa6e195d084c26ea15d904c8020,0x204842104402000809aa6e195d084c26ea15d904c801e,0x2100c81004402000809aea25d814c906ea25d904c8141e,0x110401104052ea61d950c842ea61d950c84024,0x50150401104080301020101c4080452041b2ea61d950c842ea61d950c84026,0x130501004411210c084840620413aea61d950c842ea61d950c84028,0x30501004410008040040610011015aea61d950c842ea61d950c8402a,0x130501004411210c084840620413aea61d950c842ea61d950c8402c,0x30501004410008040040610011015aea61d950c842ea61d950c8402e,0x4813040110408032040c2ea61d950c842ea61d950c84030,0x81304011044420110100e2ea61d950c842ea61d950c84032,0x4813040110408032040c2ea61d950c842ea61d950c84034,0x8c844204000405004002100110122ea61d950c842ea61d950c84036,0x48032120c8484051200c88432200c0daea61d950c842ea61d950c84038,0x212010840301001004000510101011aea61d950c842ea61d950c8403a,0x104810044110101010200eaea61d950c842ea61d950c8403c,0x1048100441000808aea61d950c842ea61d950c8403e,0x110401104052ea61d950c842ea61d950c84040,0x410108410108062ea61d950c842ea61d950c84042,0x114c40545421144444040444a1110101111280444050101011840404061110c312ea61d950c842ea61d950c84044,0x10c4c0544313148021211011880484210112188480480482110121825aea61d950c842ea61d950c84046,0x211010884441001001840431010101813aea61d950c842ea61d950c84048,0x120840210111040400510101011aea61d950c842ea61d950c8404a,0x4403100840030100c092ea61d950c842ea61d950c8404c,0x150c8444543101c40440404044b0110110111013040404061110101011284404040444a01010118402ea61d950c842ea61d950c8404e,0x313434190d0cd08c8010110001244004040710011001c00211001001c27aea61d950c842ea61d950c84050,0x43343411cd080400101111c404004601101100200440006110824aea61d950c842ea61d950c84052,0x112010482100011404000461010101815aea61d950c842ea61d950c84054,0x104810044110101010200eaea61d950c842ea61d950c84056,0x110401104052ea61d950c842ea61d950c84058,0x110401104052ea61d950c842ea61d950c8405a]⟩

def a3412 : Book := ⟨[
  ⟨[0x8ba947650321,0xba9876503214],[(0x288a02c2104c9305038a,2973909122),(0x48100c0202406048381,807485954),(0x2a0290acab0c4b10b0c30c8342d0c63303533c7a8,11090330114),(0x1084030050900f2702d074b701c8705408060784,3229845122),(0x348d09c0e094a50a89f0982e2b820088a22e82f040900589608cbd0c01105c19264c00cc1a324f8d,0)],[(454167564,[0,0],0),(0,[2472690100,58133495954],0)]⟩,
  ⟨[0x8ba947650321,0xba9876103254],[(0xa42b0c4b130c3513c3a9,11629363330),(0x2a02c0d0b4130cc0c83a8,11895685250),(0x288a2782104c932e438a,2973909122),(0x48100c8302406048381,807485954),(0x10840308c0202403c182609c0b4480541d0dc784,3229845122),(0x348d09ca7044252942a0ccb327c260b8ae124c90c023088a20e8ba0bcc00649905896080cb05cf8d,0)],[(454167564,[0,0],0),(0,[6463866020,58137297058],0x1041042082082100)]⟩,
  ⟨[0x8ba907654321,0xba9876103254],[(0x288a27821050942f038a,2973909122),(0x48100c8302406048381,807485954),(0xa0a82a42c0ac352d4322c8503403131c343107a8,11090330114),(0x10840308c0202403c182609d0b4480541c0e0784,3229845122),(0x348d09ca7044262982a0ccb308ca30942f2bc4a328300689a07ca00f8be0b8c13381623822308f8d,0)],[(454167564,[0,0],0),(0,[6463866016,58137297058],0x4020188040310080620100c4020188040310080620100c0)]⟩,
  ⟨[0x8ba947650321,0xba9872503614],[(756787904940,0x3458845ac14ac084),(191310905739,2973925506),(2887060128168,0xc941e149c083),(174114275722,147585),(0xa4a92ac310d4c333c3a9,11629396098),(0x48100c0202489048381,807485954),(0x388e0a8aa0582e2b833308ba098c90eca224478e,9156379138),(0x348d09ca705c25294303149f0bcc0080bd24078d,16670458370),(0x10840308c014242901523c9c0b4bf074b721c784,0)],[(454167564,[0,0],0),(30802,[147856,409746],282026376757440),(33882,[147860,409746],0),(0,[6463865252,58036732066],282026376757440)]⟩,
  ⟨[0x8ba907654321,0xba9872503614],[(0x288a0781402c8b04c38a,2973909122),(0x48100c0202489048381,807485954),(0xa0a80a4a90c82c2b03131c352d434310d03347a8,11090330114),(0x388e0a8aa0582f2bc333083e2f8253289928078e,9961685506),(0x348d09ca705c26298303142328c2e3049a2ec78d,9422701058),(0x10840308c014242901523c1d2742d2fc882e0784,0)],[(454167564,[0,0],0),(0,[6463865248,58036732066],0x4100188200310400620800c4100188200310400620800c0)]⟩,
  ⟨[0xa98b65472103,0x98ba10325476],[(819378,0x3250c85a814b42b208c4086),(2752680,0xa059e14a02a4089c085),(757056340396,0x3458845ac149c2b008ac086),(189935174027,0xb143c2900828084),(174116536714,44154956693635),(0x348d07c9f094a529c38d,0x3e1a5428d0830084),(0x14850dcb70b4ad23c385,1350631554),(0xa4a910cc30c4b12ac3a9,0xad4a908a8083),(0x44910ecbb124c92cc391,0xcc8910840083),(0x388e0e8ba0b8ae2a838e,0xa87230860083),(0x4090080a0100c02c0390,8623686146),(0x10840709c090a4230384,49281),(0x48106c9b0248920c381,0)],[(454167564,[0,0],0),(3681315,[1152,144],285874667913408),(3812395,[1156,144],0),(30802,[49312,394498],0),(33882,[394500,49312],285874667913408),(321,[19055136,50495634],285874667913408),(401,[19055268,50495634],0),(0,[6463964580,6463471778],285874667913408)]⟩,
  ⟨[0x8ba907654321],[(0x44331283d05842094391,4593025154),(0x382a0bc3e0644b10038e,213121),(0xac3211c34134460c43ab,13244301442),(0xa0290b0351404f1303a8,11090378882),(0x40301042205c450b8390,12381831298),(0x3427098230684e12438d,9422700674),(0x140f0b43801c150fc385,4037083266),(0x100c0901d02018120384,6450888834),(0x281e02c210503c04c38a,2973909122),(0x4030241b00806048381,0)],[(454167564,[0],0),(31858,[49312],0),(32906,[49312],0),(0,[7266681024],0)]⟩,
  ⟨[0x8ba947650321],[(80,0x50a0a1450651855017402cc093c088),(40,0x32507852816a02a4089c086),(819378,0xf053216b42b208c4085),(327828,0x1428285141650294084c086),(163978,0xb142828a0824084),(447986434458,0x68d1a165429a0864085),(223993217421,0x7c68d162c28d0830085),(756787904940,0xd162116fc2b008ac085),(189532520843,66146800009347),(120612438407,0x70e142870818084),(86151741829,1350631554),(911859728821,0xd5ab510cc103),(705096860073,0xad4a908a8083),(430756086169,0x64ca30860083),(379065041302,97518860222723),(292914610577,0xcc8910840083),(241223565710,0xa873a1030103),(137842786696,35460332224771),(396295389591,6222514178),(275684262288,8623686146),(68921393540,49281),(34460696962,541081730),(17230348673,0)],[(454167564,[0],0),(3681315,[144],0),(3812395,[1156],0),(33882,[147604],0),(30802,[49312],0),(401,[18923684],0),(321,[18923696],0),(0,[2434842804],0)]⟩,
  ⟨[0xab8967452301,0x98ba54761032,0xba9876503214],[(0x311c0749d23d370e038c,4051927170),(0x290a02c8b2851305038a,2973909122),(0x4814048300882218381,807485954),(0x211040148521d07220384,9672427138),(0x4a0292a4ab4ad3150cac0c844531464d04d53c7a8,11090249346),(0x348d4349f47d250388e080a0098a6289224b890440aa458a30bd402453a05c41305494f519128f8d,0)],[(454167564,[0,0,0],0),(0,[19377868562,6463570338,58133495954],69810528384)]⟩,
  ⟨[0xab8967452301,0x98ba54761032,0xba9872503614,0xba9876103254],[(0xa4a92ad2b50dc31343a9,11629363330),(0x4a1a80c9b22b1467183a8,11895685250),(0x310c6311c055954dc38c,4051927170),(0x290a6299e0519428438a,2973909122),(0x2110461124014880b4384,22137337331843),(0x4814048360d09218381,280193),(0x348d4358d27d1f67d256941765c9149da7081a028c2f6bca64f5bd265c90c1b02a910640a272cf8d,0)],[(454167564,[0,0,0,0],0),(0,[58133448194,19377868178,58032571538,58137297058],0x410420821041082084104208230c118608c3042082104108208c304618230c1082084104208230c118608c304208210410820841042082104118608c304618210410820841042082104108208410420821041082084104208230c118608c3042082104108208c304618230c10820841042082104108208410469a222891144841042082104111448d34445121041082084104208210410820841042082104108208410420822289114480)]⟩,
  ⟨[0xab8967052341,0x98ba54761032],[(0x308c0749d23c150e038c,4051927170),(0x281e02c8b2843905038a,2973909122),(0x48100c8300882218381,807485954),(0x108401485020880b4384,9672427138),(0xa0292a42c2b0312ac4c110c410c4d0d4321407a8,11090249346),(0x348d080a0094112443009ca728849104c1098a607c4212ccb0ccb30648e0bcaf128ca08cc505cf8d,0)],[(454167564,[0,0],0),(0,[19382371620,6463471778],0x1041042082082100)]⟩,
  ⟨[0xab8923456701,0x98ba10325476,0x89ab01234567],[(861984850354,0x3464b42b208c4084),(88134992261,1350631554),(690014650792,0xb1424089c083),(2268953379204,49281),(0xa4a94a4cf53d474c43a9,13240008834),(0x308c430b70e13806038c,4051927170),(0x288a42939051140f038a,48730164314243),(0x481404120d89b46c381,280193),(0x388e438bd4f441504330c130100c5514ae4b878e,12646450818),(0x348d434ba4e84a5284e12d4b124aa4a8a549478d,0)],[(454167564,[0,0,0],0),(36898,[1180930,148754,147602],599304238670016),(46122,[148882,1180930,147602],148328498304),(0,[19377870354,19377866642,6463471778],0x8a244512221106451222891108832289114480)]⟩,
  ⟨[0xab8927056341,0x98ba54761032,0xba9876103254],[(0xa4a94a4352d4ab33c3a9,11629363330),(0xa1280c9322b0502d03a8,11895685250),(0x308c4301d2748f26038c,4051927170),(0x290a0791e22c1428438a,2973909122),(0x1084410854148821c384,22137337331843),(0x4814048340c82218381,280193),(0x388e4382328d234b890064994654b27cba4e878e,9425127042),(0x348d4342028120494910689a46930288bd4f478d,0)],[(454167564,[0,0,0],0),(0,[58133448192,6463866018,58137297058],0x8200188200310400620800c4100188200310400620800c4100188200320800620800c4100188200310400620800c4100188200310400620800c8200188200310400620800c4100188200310400620800c4100188200320800620800c4100188200310400620800c4100188200310400620800c8200188200310400620800c4100188200310400620800c4100188200320800620800c4100188200310400620800c4100188200310400620800c8200188200310400620800c4100188200310400620800c4100188200320800620800c4100188200310400620800c4100188200310400620800c0)]⟩,
  ⟨[0x98ba54761032,0x98ba10325476,0x89ab45670123],[(852148,0xd193458d07ac16d142818d05320ac023408cc08b),(2916530,0x3258b07b216c943218a052d0ac822e08c408a),(260101620111,0x3c58d0a7478f183c50f0a3c20e0844089),(208509796748,0x1c183058c0a3050a0a2c20c0838088),(193462583691,0x682a1162c50b0a402130828087),(2375289209226,0x1e14502910a282190824086),(721068,0x9c2ac50b02a808ac085),(88133550469,0xf86a80aa08850810085),(0x4491444c952526458391,0x2322446910840084),(0x4090440c05012f45c390,0x808101c7c083),(0x348d434a54954a46838d,0xa069a0864083),(0x388e438ae4b94146438e,9157034114),(0xa4a94a4b14c54753c3a9,0xad4b550a0083),(2752680,590337),(70936756612,49281),(0x4814048942512408381,0)],[(454167564,[0,0,0],0),(3811363,[144,1154,1154],0),(3681315,[1154,1152,144],148328498304),(36898,[148882,1180930,147602],148328498304),(3680299,[1152,1154,144],139604279424),(30802,[148112,394498,147602],139604279424),(28770,[394498,394498,49312],0x82044102208110408820441022289114480),(321,[50497042,151389570,18923682],0x82044102208110408820441022289114480),(3812395,[1154,144,1154],0),(46122,[1180930,148754,147602],139604279424),(33882,[394498,147984,147602],148328498304),(29818,[148114,147602,394498],0),(353,[50496914,151159314,50495634],148328498304),(401,[151159442,50496786,50495634],139604279424),(417,[151389570,50497042,18923682],0x82044102208110408820441022289114480),(0,[19377871378,19377866258,6463471778],0x82044102208110408820441022289114480)]⟩,
  ⟨[0xab8927056341,0x98ba54761032],[(758802874796,0x3458845ac14ac084),(191313232267,2973925506),(688034939304,0xc941e149c083),(172302336394,147585),(0x4491088a2058962ec391,9162719362),(0x409007c9f05c972f8390,10502783106),(0x388e08ca3064992e838e,0x231c8068e1a34084),(0x348d080a00689a2f438d,196737),(0xa4a90d4b513ccf30c3a9,11629445634),(0x308c0749d060982dc38c,4052140162),(0x1084014850208821c384,1350615170),(0x48100c8300882218381,0)],[(454167564,[0,0],0),(30802,[394496,49312],0x4100188200310400620800c4100188200310400620800c0),(33882,[49312,394498],0),(0,[6463915296,6463471778],0x4100188200310400620800c4100188200310400620800c0)]⟩,
  ⟨[0xab8967452301,0x89ab41270563],[(2956114821548,0x3258747ac18b02ac08ac086),(260332962191,0xf183c28f0844084),(2887093649832,0xd141c18a02b4089c085),(208507634060,52951586668675),(707211280809,0x2b52902a908a8084),(88132927877,1350631554),(845086015921,0xd58ad08c0083),(2268500836740,49281),(0x449128c45100af2c0391,0x2f22947111c40084),(0x388e2884e094ca29c38e,213121),(0x40902802a124a632c390,0x2620b86901a7c084),(0x348d27c330b8c130838d,491649),(0x288a2782104c8b2e438a,2973909122),(0x48120c1b048892d8381,0)],[(454167564,[0,0],0),(46114,[1197330,147602],0),(36906,[148882,147602],0),(28770,[147858,409746],0),(29818,[147602,147858],0),(0,[19348785058,6463471778],0)]⟩,
  ⟨[0xab8927056341,0x98ba14725036],[(0x4491088a210016258391,0x1120447111a40084),(0x409007c9f1241725c390,70854102990979),(0x388e08ca30941926438e,3785572482),(0x348d080a00b81a26838d,196737),(0xa4a90d4b50ac4f33c3a9,11629363330),(0xa0a80c8b20d0503403a8,11895636482),(0x308c0749d0701826038c,4052140162),(0x288a0789e04c1425038a,2973909122),(0x1084014850b408220384,1350615170),(0x48100c8304802208381,0)],[(454167564,[0,0],0),(32874,[394496,49312],0x48042402120109008480424021201090080),(35954,[394496,49312],0x48042402120109008480424021201090080),(31874,[394496,49312],0x48042402120109008480424021201090080),(34954,[394496,49312],0x48042402120109008480424021201090080),(0,[58133448192,7266681024],0x48042402120109008480424021201090084804240212010900848042402120109008480424021201090084804240212010900848042402120109008480424021201090084804240212010900848042402120109008480424021201090084804240212010900848042402120109008480424021201090084804240212010900848042402120109008480424021201090084804240212010900848042402120109008480424021201090080)]⟩,
  ⟨[0xab8967452301,0x98ba54761032],[(393368,0x306170860c18146079808582980a68089),(196748,0x281941a0b087060c143c60c082828c0a3808a),(80,0x50a0a1450174194615407cc092c2d00b3c08a),(40,0xb142816c941e14a07a408982a80a9c089),(327828,0x3c1450a0a145079908e82940a4c088),(163978,0xb0534142c50a083c50f084429e0a24089),(380476752278,0x2a22988962c448961654086),(294493143441,0xb08911e442111640085),(2228360,0x12020810102080a1c085),(2162820,0x34084c21716c82150888705080c088),(432066707865,0xcc71932387190ad4085),(242903187854,0x341cb858e0a34084),(2818220,0xd162116c961d1eb02a70aac087),(260099752335,0x371ed078f163c28d0a5c086),(191313232267,0x3916bc832162c29a0a48086),(449263403418,0x68d0d1af4083),(225706492301,0x251a5c6a71aa4084),(852148,0x3d20d19320b0c084),(397673447831,0x10205cbaf0b1c084),(277296447888,0xc88100ac8083),(913573003701,0xd5aa953354c76518085),(707212788137,18877284610),(819378,737921),(88132927877,98433),(36542972290,541081730),(19346276737,0)],[(454167564,[0,0],0),(3812395,[1154,1154],0),(3680299,[1154,144],0),(46122,[1180930,147602],0),(3811363,[1152,144],69810528384),(29818,[394498,147602],69810528384),(30802,[394498,49312],69810528384),(401,[151389570,18923682],69810528384),(3681315,[144,1154],0),(33882,[147602,394498],0),(28770,[148114,147602],0),(417,[151159442,50495634],0),(36898,[148752,147602],69810528384),(353,[50496786,50495634],69810528384),(321,[50496786,18923682],69810528384),(0,[19377866002,6463471778],69810528384)]⟩,
  ⟨[0x89ab45670123,0x9ab856741230,0xba9876503214],[(0x290a02cb90851305038a,2973909122),(0x50126c0200cb6018381,807485954),(0x4a02930d430ad2b4c42c0c8cc531464d03553c7a8,11090330114),(0x1084410a447005074bf2dd3703c0741c08320784,3229845122),(0x348d434254940e47c26308202e93a0a8c05002248916041104b82305c110bcc9524cb4f519068f8d,0)],[(454167564,[0,0,0],0),(0,[6463915170,19377865106,58133495954],0)]⟩,
  ⟨[0x89ab45670123,0x9ab856741230,0xba9876103254],[(0xa52950c2b11d315343a9,11629363330),(0x4a02c2b0cc531444d03a8,11895685250),(0x290a4780b0853944c38a,2973909122),(0x50126c0200d03018381,807485954),(0x1084410a4470082210c0749d3200f23cb7254784,3229845122),(0x348d4352709525044910a8aa47c26298cb52c41504964594208cba4e90e0cd334ec404b89a114f8d,0)],[(454167564,[0,0,0],0),(0,[58032571538,19377868178,58137297058],0x14414420a20a2100)]⟩,
  ⟨[0x89ab05674123,0x9ab856741230],[(0x281e02cb9084140f038a,2973909122),(0x41b26c0200cb6018381,807485954),(0xa029110c430c2c0ac4d334321183511c503307a8,11090330114),(0x1084090a407005074bf0e0b803cb702095320784,3229845122),(0x348d09c250388e080c2098413042a0ecbb2e81105c97100c008ccb1142f0404a328960f81a324f8d,0)],[(454167564,[0,0],0),(0,[6773948596,19377865106],0)]⟩,
  ⟨[0x89ab45670123,0x9ab856701234,0xba9876103254],[(0x288a4780b0853924c38a,2973909122),(0x48126c0200d03018381,807485954),(0x2a1280a5290b1430acab3314c11cc72c4353347a8,11090330114),(0x1084410a40751d0210c4dc9c3200f23cb8254784,3229845122),(0x348d4352709926044910a8aa2e93a094a532d4b1014025916508230f8be438334cd201052f114f8d,0)],[(454167564,[0,0,0],0),(0,[58032571538,19377868178,58137297058],0x8a28a28288288414414420a20a2108a28a28288288414414420a20a2100)]⟩,
  ⟨[0x89ab05674123,0x9ab856701234],[(0x288a02cb90841425038a,2973909122),(0x48126c0200cb6018381,807485954),(0xa029110c430c2b0b0322c84d334470d0351407a8,11090330114),(0x1084090a407405214382e0bf2dc0703c08320784,3229845122),(0x348d09c260388e0ecbb30825100c00882a080110bcaf05c97104c132c3e2f82e0403308c1a328f8d,0)],[(454167564,[0,0],0),(0,[6463915172,19381928098],0x1041042082082100)]⟩,
  ⟨[0x89ab45670123,0x9ab856741230,0xba9872503614],[(758804840876,0x3458845ac14ac084),(193461109131,2973925506),(5086085480872,0xc941e149c083),(176261759370,147585),(0xa52930d434ac4d0d43a9,11629396098),(0x50126c0200cb6424381,807485954),(0x388e438c2508264992a12cba4e8332452226478e,9156379138),(0x348d435270952505c3047c2f514904413d50078d,16670458370),(0x1084410a44911c0150c0b41d2fd3f41d3743c784,0)],[(454167564,[0,0,0],0),(30802,[394498,147858,409746],0x2042042102102100),(33882,[147858,394498,409746],0),(0,[19377868562,19377865106,58036732066],0x2042042102102100)]⟩,
  ⟨[0x89ab45670123,0x9ab816745230],[(0x289e084a10f0bc0e438a,2973909122),(0x49b018860d8b600c381,807485954),(0x2a02b2acb1118c62d0b210ccf2d4a9340ac31c7a8,11090330114),(0x10842909c03c8f01c870fcbf2b4372609d220784,3229845122),(0x348d29c252942a2a89f0409025845314a22c0402b897108bd2cca0264af238ce28c9a298be244f8d,0)],[(454167564,[0,0],0),(0,[6463570082,19348767140],0)]⟩,
  ⟨[0x89ab45670123,0x9ab856701234,0xba9872503614],[(0x288a4280b42c142e438a,2973909122),(0x48126c0200cb6424381,807485954),(0x2a1280a5290c8c350c31319460b12c2ad2b51c7a8,11090330114),(0x388e438c2508254952a12c9f0bc33244bd26478e,9961685506),(0x348d435270992605c302e93a0b9452411008c78d,9422701058),(0x1084410a44901d474054302d2dd372fd3f43c784,0)],[(454167564,[0,0,0],0),(0,[19377868562,19377865106,58036732066],0x8a2445122042042114488a2440840842289114480)]⟩,
  ⟨[0x9ab816705234,0xab8923016745],[(0xa4a90acab134470c43a9,11629363330),(0xa0a80b0ac1184c0c83a8,11895685250),(0x288a22c390789e28438a,2973909122),(0x4812080600cb626c381,807485954),(0x10840749d02007054372dcb80b40503c0c060784,3229845122),(0x348d098a60f8102404b0e8ba3043d0c0b0080a0044420ecbb0ccb30bcc009ca707c9f038aa128f8d,0)],[(454167564,[0,0],0),(0,[19349062308,19348471970],0x1041042082082100)]⟩,
  ⟨[0x98ba10325476,0xb89a74563012,0xa98b21036547],[(819378,0x3250c85a814b42b208c4086),(655528,0xa059e14a02a4089c085),(2960108224940,0x3458845ac149c2b008ac086),(2392485839243,0xb143c2900828084),(176265953674,44154956693635),(0x350d528be4f8a749c38d,0x3e1a5428d0830084),(0x1485414bf4fc9d23c385,1350631554),(0xa4a94a4c751d3153c3a9,0xad4a908a8083),(0x41104bcbd4f4b04c0390,0x8080c0858083),(0x10844110c4e088420384,6444597378),(0x4814049244909408381,362241),(0x388e438c15051628d23524aa4a8bb4ecc250878e,0)],[(454167564,[0,0,0],0),(3681315,[144,1154,1156],0),(3812395,[1152,1154,144],599304238670016),(30802,[394498,394498,49312],148328498304),(33882,[148112,394498,147604],599304238670016),(321,[50496786,151389570,18923684],148328498304),(401,[151389570,151389570,18923696],0x8a244512221106451222891108832289114480),(0,[19377871122,58133448194,2434842804],0x8a244512221106451222891108832289114480)]⟩,
  ⟨[0x8ba947210365,0xb89a70523416],[(705198014889,0x3152785a914a0084),(189482189195,2973925506),(2938650018219,0xd55a114a8083),(174114275722,147585),(0xa0a80d032118c61403a8,11895685250),(0x442729c2e080bd138391,8625848450),(0x38302c04907cbe11438e,8351072386),(0x4810181202489008381,807485954),(0x348d0ccb305c403002232ca3128900a8bb29478d,9422701058),(0x1084060980543f2fc073209d0e08f09085270784,0)],[(454167564,[0,0],0),(33874,[49312,394498],0),(30810,[147860,409746],0),(0,[2472722868,58032570514],0)]⟩,
  ⟨[0x89ab45670123,0x9ab856701234],[(0xacab2c432318473343ab,13244203138),(0x2a02930c2c3303533c3a8,11090378882),(0x4090104bb088ae05c390,12381831298),(0x348d098ba08cc906838d,9422700674),(0x14852fc0f2542d21c385,4037083266),(0x10842901d2dc08320384,6450888834),(0x288a02cb90849305038a,48730164314243),(0x48126c0200cb6018381,362241),(0x388e308250a89f258200bcc02f4110f8cb32878e,0)],[(454167564,[0,0],0),(0,[6463915170,19381928098],0)]⟩,
  ⟨[0x89ab01674523,0x9ab856701234],[(0x44911384005896288391,4593025154),(0x388e114250649928c38e,213121),(0x288a084a102c9404c38a,2973909122),(0x48126c0200cb6018381,807485954),(0xa0a80b0ac0a4503404331ccc13cab118352c47a8,11895636482),(0x348d0a8aa0981a268422f8cb124900f43327c78d,13717668354),(0x1084090a4074082200c2e0c80dc8f01c18270784,0)],[(454167564,[0,0],0),(35954,[410256,409746],282026376757440),(34954,[147984,409746],282026376757440),(0,[6463915168,19381928098],0x4020188040310080620100c4020188040310080620100c0)]⟩,
  ⟨[0x89ab45670123,0x9ab856741230],[(80,0x50a0a1450651855017302500b3c088),(40,0x32507852816902280a9c086),(327828,0xf0514282851416502140a4c087),(163978,0xb142820a0a24084),(397671121303,0x5cb97164c2170a58085),(277294875024,0x8081016302100a3c085),(139723932040,0x6020810102080a1c085),(70936756612,0xc8205080c083),(913571004853,0xd5aa952d54c764d45b50ad0087),(707646898601,0x4652ac5b10aa8084),(37413290370,26423179886723),(19780387201,0x8408d0288283),(0x449132c410ccbb264391,0x8c7112238703),(0x388e308260a8ba25838e,0),(819378,13445579394),(449261502874,0x68d1a1654283),(225704493453,0x7c68d162c283),(758803268012,0xd162116fc283),(192082887051,246401),(0x14852fc1d03cb7254385,0)],[(454167564,[0,0],0),(3812395,[1154,1154],0),(3681315,[144,1154],0),(33882,[147602,394498],0),(30802,[147602,147858],0),(401,[50495634,50495890],0),(321,[19021986,50495890],0),(0,[6463570082,19377865106],0)]⟩,
  ⟨[0xa98b61432507,0x89ab45670123],[(852148,0x3458b05b414c82b408cc086),(2818220,0x845ac14b02a808ac085),(191313232267,0xb142c28b0828084),(688372416936,0xc941e14982a4089c085),(174114931082,74942624448643),(122524746119,0x1c38c0a142870818085),(88131748229,0xe88850810083),(0x449108ca312c26298391,4572053634),(0xa4a90acab10c4731c3a9,0xad4cd08c0083),(0x5c9707c9f11440300397,0x5cb9a0864083),(0x348d0f4bd09c4a32838d,0xc06be083c083),(0x388e088a21084130438e,9156510210),(0x10840dcb709048320384,49281),(0x4810d8b606c12248381,0)],[(454167564,[0,0],0),(3811363,[144,1154],0),(3680299,[1156,144],0),(30802,[148116,147602],0),(33882,[147984,147602],69810528384),(353,[19055136,50495634],69810528384),(417,[50497044,18923682],69810528384),(0,[6463882788,6463471778],69810528384)]⟩,
  ⟨[0x89ab41270563,0x9ba813605724],[(0x48126c02018862d8381,807485954),(0xa0a82d0c70d44c330c32c8292a444118c63407a8,11090330114),(0x10842b40b22c21284bc0dcb7228182549d0148c21cc80fcbf2501e278b84,2692974210),(0x348d104c12f83a2e816258af0388e2c026088a2100c00a8bd0689a28c3b05c2e0649f29c91124f8d,0)],[(454167564,[0,0],0),(0,[19377871250,6729810102],0x1041041043082082082180)]⟩,
  ⟨[0xba9836147250,0xa9b825346170,0x98ba10325476],[(0xa4a91354d4d4ab0c43a9,11629363330),(0xa0a84a146130d00b03a8,11895685250),(0x404920188620cb6424381,807485954),(0x10844108741cb74dcc82711c4289503c8f43c98250bc2310c020242e0b84,2692974210),(0x348d434904403a2e93a3281f27d1f2bca248840500cb044914453d524ce268ae25c452390e0a8f8d,0)],[(454167564,[0,0,0],0),(0,[19377871378,58032571795,6463471778],0x2081104088204410220811040882044102208110408820441022081104088204410220811040841041882083228a2620820c4104191451310410620820c0)]⟩,
  ⟨[0xa9b865742130,0x98ba10325476],[(2752680,10748543106),(0xb0442c8461302ac,0xc96270aac083),(0x348d07c9f1281a2f838d,0xf868b0a30083),(0x14850749d0fc0f054950e4372b4585,65665),(0x2a447134cd2d4432c43a9,11629396098),(0x20412018862d81b224381,807682562),(0x10840709c22818050bc020882e0584,2693302018),(0x388e080a0104a61141725c1112ccb28c400ecbb2cc3a258af108ae2c0b8e,0)],[(454167564,[0,0],0),(3812395,[1152,144],0x10402080a2080410140),(321,[52609571,50495634],0),(0,[6463964579,6463471778],0x10402080a2080410140)]⟩,
  ⟨[0x9a8b16435207,0x9ba853241760],[(0x388e094a5128ca2e838e,213121),(0xa4a90acab134cd30c3a9,11629363330),(0xa0a8118cc310503403a8,11895685250),(0x4362d88301886248381,807485954),(0x348d100c0124c93083d2f44b32c22138ce0ecbb040962cc3e2f897268b8d,4322427394),(0x10840dcb704c932e40721c483201c060980e0b8028952843c2f094220b84,0)],[(454167564,[0,0],0),(35954,[147600,410000],0x41208082090404104820208241010412080820904041048202082410100),(0,[19349110947,6463570339],0x41208082090404104820208241010412080820904041048202082410100)]⟩,
  ⟨[0xb98a75463102,0xab8967452301],[(80,0x50a0a14500b3c084),(40,10748543106),(3110748766645,0xd5ab50ad0083),(707212886441,0xad4ab0aa8083),(0x2014250980e0288,35461408080003),(36543168898,541081730),(19346375041,807682562),(72235889069589124,2693022338),(0x449105c9708c990f42f2bc3b104591,75252426311427),(0x388e05896088900e8262982010058e,0),(2646741254554,7034192514),(2422882255245,8348942978),(0xb0322c8b41102ac,13514785410),(0x148504c9301c8f0e40b22c1d0dc585,0)],[(454167564,[0,0],0),(3812395,[1152,1154],0),(321,[50496019,19021986],285943387398336),(0,[58032570899,19348471970],0x20820c41041882083008208310410620820c0)]⟩,
  ⟨[0x8a9b06134257,0x89ba45320176],[(0x4812d89200882018381,807485954),(0xa0a831c4c330292a4cf1404330c352d44d0ac7a8,11090330114),(0x10842f0483209d24c082200a22898278242fca12dc8b070142508c2b4b84,2692974210),(0x348d3144b32c20280990f8be28cc02cc9f094a5088a2324c10582e0689a238ca2c0420443d2f4f8d,0)],[(454167564,[0,0],0),(0,[19377871378,2434842804],0x1041041043082082082180)]⟩,
  ⟨[0xb89a34527016,0x8ab946310275],[(0xa44330c312c44713c3a9,11629363330),(0xa0a8130cc118c60c83a8,11895685250),(0x481048860088206c381,807485954),(0x1084054950f0bc01485320a1074392e4142709e0e00b01c372dc0a228b84,2692974210),(0x348d05896114c505c97138ce0988e12ccb28c2f100c02809f104ae044910e8ba0f425064900c0f8d,0)],[(454167564,[0,0],0),(0,[6463980708,19348373667],0x41041082410090406104104209040241018410410820820841041042082082100)]⟩,
  ⟨[0x9b8a13065742,0xba8976413205],[(0x481024860d802048381,807485954),(0xa0a811cc70acab130cc110c40a44d140322c47a8,11090330114),(0x108402c8b01c871200c0288a02088278382e00f04c930149c054b7050b84,2692974210),(0x348d104c10409012ccb108c024420280493243b2ec0e0689f09ca705c972e84a0b8ae28816258f8d,0)],[(454167564,[0,0],0),(0,[6463866016,58137297060],0x410418820831201202082083104106240240410410620820c0)]⟩,
  ⟨[0x9b8a57461302,0x98ab10235467],[(2752680,10748543106),(0xb0322c84c0d02ac,0xc96270aac083),(0x348d094a5128ca29c38d,0xf868b0a30083),(0x148504c930b4ad0fc372e40703c585,65665),(0xa4a90c4b10d4b513c3a9,11629396098),(0x481024890d8b6008381,807682562),(0x10840288a12024290382f008030584,2693302018),(0x388e0b8ae0bcaf3083d32ca205c910584532426100c00e8b00a890280b8e,0)],[(454167564,[0,0],0),(3812395,[1156,144],0),(321,[50496016,19021988],0x4020188040310080620100c4020188040312090624120c0),(0,[58032576020,2434842804],0x4824188040310080620100c4824188040310080620100c0)]⟩,
  ⟨[0x9ab856701234,0xb98a75463102],[(0x34a62c0222ec4932438d,196737),(0x4812088924803018381,807485954),(0xa0a90c4b12c82b0d0b4310cd0b04c3304f33c7a8,11090330114),(0x388e29416258a72bc1007c332cca032c230b8ae0f4ba25c2a2f840328b8e,4592927234),(0x10842740a2282d2b40c25421290072e49e2e0372dc1c120c82203f214b84,0)],[(454167564,[0,0],0),(34922,[410258,147600],0x12082090410e24104120821c0),(0,[19382322850,58003079331],0x12082090410e24104120821c0)]⟩,
  ⟨[0x9ab856741230,0xb98a75463102],[(80,0x50a0a14500b3c084),(40,10748543106),(913975787957,0xd5ab50ad0083),(2906368164265,0xad4ab0aa8083),(0x20882e094320288,35461408080003),(2235832566146,541081730),(2218501652865,807682562),(74382444973326980,2693022338),(0x44913041725c4b32c192ccc908c591,75252426311427),(0x388e29816258b02b8100882a2a858e,0),(450068971930,7034192514),(226109276557,8348942978),(0xb0ac310b23302ac,13514785410),(0x1485274930b4ad03c950840721c585,0)],[(454167564,[0,0],0),(3812395,[1154,1152],0x1041042082082100),(321,[50497170,18923683],0),(0,[19377866386,58003079331],0x1041042082082100)]⟩,
  ⟨[0x9ab852701634,0xb98a75463102],[(868533,14238417026),(0xa4b10accd13c2a9,0xad4a40aa0083),(0x34af0ccb3308ba10038d,0x8c68b0a30083),(0x14852701324c242900f254c801c585,65665),(0xa0b20d0b4310cc1183a8,18338136194),(0x4812088924803018381,807682562),(0x10842740a228ad25021060982e4584,2693744386),(0x388e2b8162582a2a8a6040cb080302c0ca0f4bd27c2213841094bb264b8e,0)],[(454167564,[0,0],0),(3681323,[144,1152],0),(425,[50497170,18923683],0x1041042082082100),(0,[6463866530,58003079331],0x2082084104104208208210020820841041042082082100)]⟩],
  [],
  [0,16353,0,16353,0,16353,0,671120068984899,671115496704067,16353,0,16353,0,0,0x101433310440310484434050ccc4100841210811a62e941c850da62e941c850d80e,671120068984899,671115496704067,671120068984899,671120068984899,16353,0,0,0x8888851008442222221400210080daa62d851c940e2ea51c940d8412,16353,0,0,0,371471072378947,671120068984899,671120068984899,671120068984899,977,0,16353,0,16353,0,16353,0,750011232061443,750006718220355,16353,0,16353,0,0,0xc15430d412000c402004c15430d4120084003004142ea25d914c806ea25d914c80426,750011232061443,0x14c2404c12210c8022054c2404c10048021000c132a62d951c840e2ea51d940c8426,671120068984899,605148364670019,750011232061443,0x141305011100c412210d41305011000c41210812262e940d851ca62e851c940d826,750006718220355,671115496704067,605143788472387,750011232061443,671120068984899,605148364670019,16353,0,671120068984899,671115496704067,16353,0,750006735783939,750011214497859,605148364670019,605143788472387,16353,0,0,0xc88320440031008c883204440041000c11262e951d840ca62e951d840c82e,0x8c23220c4403104888332080110080e2a26d915c804e2e691d580c482e,0xc8832308011008c883230844031040f22ea41d950c86a62d950c841c2e,16353,0,0,0,454192142518275,0x101430884220088824050c20008802100810aa62d951c840e2ea51d940c8434,305242676659267,671120068984899,454192142518275,0x10c240484220488033050c21048443100810aa26d915c804e2e691d580c4834,371471072378947,605148364670019,454192142518275,750011232061443,750011232061443,750011232061443,977,0,16353,0,16353,0,16353,0,16353,0,16353,0,671120068984899,671115496704067,16353,0,16353,0,16353,0,16353,0,0,0x1150c4404c11100c412110d150c4404c1100841210814262e941c850da62e941c850d84a,671120068984899,671115496704067,671120068984899,671120068984899,16353,0,671115765661763,671119800027203,16353,0,16353,0,0,0x8c88853230c440311088c8332322140021000c132a62d941c850e2ea51d840c9452,16353,0,0,0,371471072378947,671120068984899,671120068984899,671120068984899,977,0,0,0,671120068984899,671115496704067,671115496704067,671115496704067,16353,0,16353,0,16353,0,0,0,16353,0,0,16353,0,0,0,0xd0c0c534321088432200c8823433114c0d04000880031000c18aa62d951c840e2ea51d940c8472,0,977,749445365417987,304331069900803,0,16353,0,16353,0,16353,0,0,0,16353,0,0,16353,0,0,0,977,0,0,0,0x1103414314188021000c0024410d10d04520084003000816ae925d814ca06ea05d924c81490,0,16353,0x919419504843,422785193920579]⟩

def a2612 : Book := ⟨[
  ⟨[0x67ab89014523],[(63,0xa8abf1efc2bc06f8085),(50528515,0x301962a141860a08085),(344213,0x151e687950a50084),(252641551,0x64b0a0a38083),(0x582609429064296,5916442754),(0x5c2e0d42b074297,0x1d2e5c2920a70084),(0x182408409060286,4844535938),(0x7c3e0dc2f0f429f,0xdcfb70a78083),(0x343804c0e0d028d,84013061013635),(0x1c2c0c40b070287,0x703870a28083),(0x6c1e0d8270b429b,8110244482),(90775972215063173,65665),(0x40804002010281,0)],[(8830587504654,[0],0),(71153357853,[1152],0),(572663852,[147606],0),(623521820,[65696],0),(6303771,[18940064],0),(52346,[2449539254],0),(43178,[2155905216],0),(505,[311393550528],0),(0,[40134330319062],0)]⟩,
  ⟨[0x97b6a8315042,0x69a78b034125],[(180363,0x34167858c167458b0a3828c0e5c58b0c3430b062808c),(63,0x3f3ccc63f3ae82b80efcbb90cfc1bc06f808a),(203620620,0x150e4860c0c3018f0634086),(506249502,0x78e9e0a6439e2e7831d067c087),(103039238,0x443060a1c31c1a18185061c087),(2231927045,0x161c6028d0a6019b0610086),(489111837,0x131c7439d2e746a40670086),(0x388e2c4160a428e,0x383971c3868e063c085),(0x348d2943208c28d,0x1a1a3439a066c084),(0x1c87254260a8287,0x5c3870650083),(0x3c8f2d4360ac28f,7280115842),(0x7c9f2dc3e0bc29f,0xbcf9f2eb8083),(2534113559,328065),(0xc8325024028283,32897),(0x48121020008281,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1152],285943387398336),(606610460,[525570,147602],34087104),(589442100,[147730,147602],0),(5260339,[134381842,33718418],285943387398336),(47290,[17247159442,4315971746],34087104),(556018748,[147602,278802],0),(572927020,[278930,147602],0),(4481067,[33718674,134381714],285943387398336),(40170,[8623669650,17200971938],34087104),(4343907,[33718418,33718546],285943387398336),(46322,[8623670034,4315971746],34087104),(53338,[4316250914,4315971746],0),(505,[2203341603618,2203341324450],285943387398336),(0,[282578808865570,282027702124722],34087104)]⟩,
  ⟨[0x976a8b310425,0x7698ba103254],[(63,0xfceb318fc5bf0ee03bc06f8087),(201605388,0x11183058c0e2c38f0634086),(191313297803,97137939611779),(487375133,0x6839e0670083),(121134023047,1885438082),(0x7c9f0dc3d2f829f,0xbcf9f0678083),(0x388e0542c2c828e,92843777704067),(0x348d0c4b104c28d,84014667169923),(0x481080a0008281,32897),(0x3c8f0d4b50f0ba05c1b26c2b0d858f,6205800834),(0xc83090a40c0980180a22809050583,0)],[(8830587504654,[0,0],0),(71153357853,[1155,1152],34087104),(572664892,[32928,263424],0),(5400635,[33718675,33718418],9150188396746752),(4872283,[67273107,33718418],9150188396746752),(4473955,[18907299,67372416],0x20820c00104106010410620820c0),(47338,[8623669651,8623669394],0x20820c4104188208310410620820c020820c0),(505,[552475951667,1103829696674],9150187340046528),(0,[0x8080b2220233,282578808504482],0x10410620820c4104188208310410620820c0)]⟩,
  ⟨[0x687a9b021435,0xb6897a502314],[(63,0xb09bf3ad84b80efc1bc06f8087),(153239817,0x14124c48e0e2418a0620086),(311443,0x1d26ac3930648084),(489521437,0x6839e0670083),(0x1c872e01a094287,1885438082),(0x5c972f01b0b4297,0x1b2e6c1980658084),(92414777353142917,1621164162),(0x7cbe0bcbb0dc29f,0xdcf9f0678083),(0x48104084020281,8833676263811),(0x3c8f2e8272e428f,8084717954),(0xc832a012090283,411009),(0x2c8b2a8160989c2640d054b22d058b,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1152],0),(606220316,[147602,525568],0x1041041043082082082180),(572924988,[147730,147602],0),(4477003,[67272978,33718418],0),(44266,[8610988322,8623669394],0x20820820860082082082180),(45210,[4316135714,8610971810],0),(505,[1103829860642,1103829729442],0),(0,[0x8080b2230132,0x40101018100a2],0x1041041043082082082180)]⟩,
  ⟨[0x98ba67325401,0xba7986541320],[(63,0x311cfc33c06f8084),(229518,61782574219395),(0x3cb30d4b50e428f,0x1e1e3c30c067c084),(0x18860308c028286,0x110c6cb85061c084),(0x970749d2d81b2f0a72b4417,5375361154),(0x7cb70f4bd0ec29f,0xdcf9f0670183),(0x48201084020281,8835286811011),(0x830148524809250a2290403,312193),(0x1c8724c0d23415254b202c96064b428c9c298a52b0887,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1155],0),(555886644,[147602,263427],0),(50290,[8611168418,34380775715],0),(505,[2207636521122,4402364612899],0),(0,[282577474912434,0x4040101810123],0)]⟩,
  ⟨[0x78a96b124305,0xab9678453012],[(63,0xfcdb514fc6bf0ee03bc06f8087),(168050954,0x11143450a0e34389062c086),(224280281485,97207195992195),(455524635,0x703980668083),(120949719431,1885438082),(0x7c9f0f42f0ec29f,0xbcfaf0678083),(0x481080a0010281,8834481570179),(0x2c8b0c4b1038a6264130b02529458b,230785),(0x3c392e4b60f0330789e29c9d0b458f,6205669762),(0xc83084a1018a2050090480c014583,0)],[(8830587504654,[0,0],0),(71153357853,[1155,1152],0),(589441084,[147728,147602],0),(5401659,[134381843,134381714],0),(4610155,[67272979,33718418],0),(4736083,[67272979,33718418],0),(47322,[17247158547,17213603986],0),(505,[1102212841779,4402364809378],0x1041042082082100),(0,[282577457987891,565153297072290],0x2082084000410410801041042082082100)]⟩,
  ⟨[0x7a98b6143250,0x978b6a312504],[(63,0xfceb612e03bc06f8085),(2637005085,0x14126839e0670084),(2300903689,61815860101251),(0x1c87294312c4b8038387,1885438082),(0x7c9f2f4b72f829f,0xbcf9f0678083),(0x234342d09628c28d,97209611911299),(0x2c8b2a49527028b,92739893100675),(0x20490008a0220281,32897),(0x3c8f2b4352d43c2f097278b329c58f,6205669762),(0xc832849126012018b02908a2a0583,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1155],0),(572924988,[263424,32928],0),(4477003,[67372416,18907299],0),(44266,[8623670162,8610939043],0x12082410a2410482140),(505,[2207646943634,311393550531],0x24104821448209042804820904289041208512082410a2410482140),(0,[565157600381330,0x8050808080c3],0x12082410a24104821448209042890412085009041208512082410a24104821448209042804820904289041208512082410a2410482140)]⟩,
  ⟨[0x8967ba230154,0xab6789450123],[(63,0xfc7bc06f8083),(252494095,3227746434),(52478211,97480198881411),(0x54950689a2a425258395,5647958146),(0x7c9f0ec2f0dc29f,0xdcfb70a78083),(0x48124020010281,17628158608003),(0x1c870c8b2038ac28c13070382e0587,213889),(0x5c970e8ba0b8ad0d42706c1e0e4597,7833158274),(0x148504892028a80902128406060585,0)],[(8830587504654,[0,0],0),(71153357853,[1155,1152],0),(623521820,[541328,147602],0),(6303771,[67273363,268599442],0),(52346,[8623669907,34380972194],0),(505,[1102235976499,4402364580002],0x1041042082082100),(0,[282578808619811,563502695612594],0x1041042082082100)]⟩,
  ⟨[0x86ab97204531,0xb79a86513420],[(63,0x292cfc33c06f8084),(360598,96969093922947),(0x5c2b2ac1e0b4297,0x1e2e5c314067c084),(0x188605094048286,0x90c6c785061c084),(0xf23cba0749d0b8b30f040f,3227746434),(0x7cbb0bcaf0f429f,0xbcf9f0670183),(0x40220808010281,8833139327363),(0x320c0a228052140c288403,181121),(0x1c870a8aa054950709c0b0ac08ca304c1a2d02522c887,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1155],0),(556016692,[147600,263427],0),(42162,[8611037348,17200906531],33620160),(505,[2207636390052,2203341357347],282026376757440),(0,[282577487397044,0x4020101810123],282026376757440)]⟩,
  ⟨[0x78b96a125304,0x6798ab013245],[(63,0x2534fc2bc06f8084),(426138,0x6829a066c083),(0x6c9b0d4b507829b,0x1e369c298067c084),(92414364799746693,0xa0a5c7860610084),(0xf23c392e43c2d82b2b840f,3227746434),(0x7c9f2f42f0ec29f,0xbcf9f0670183),(0x48104090010281,8832065585539),(0x320c112443005006030403,181121),(0x1c87264340a80e2382328c29070130c4ac2540d098887,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1152],0),(556017708,[147606,263424],0x1041041043082082082180),(38098,[8627814944,4315971746],0x8040310080620100c0),(505,[1103829795360,1103829696674],0x10080620100c4020188040310080620100c0010080620100c4020188040310080620100c0),(0,[0x8080b2420236,282578808504482],0x20100c402018820820821840201804020188040310080620100c410410410c20100c4020188040310080620100c0)]⟩,
  ⟨[0xa9678b430125,0x7689ba102354],[(63,0x3f2ee433c06f8084),(388350231,74978324480131),(2248802566,57553910349955),(0x2c8b094a50c8b206838b,2959245442),(0x7c9f0bcaf0f429f,0xbcfaf0678083),(0x48128010008281,8834481504643),(0x1c87098a60e0162582a238290b0587,230273),(0x3c8f09ca70f0362d83a06c9b0b458f,7279411586),(0xc83090a40c0122480a06005224583,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1152],0),(589442100,[147600,278802],0),(5260339,[33718416,33718546],0),(47290,[8623670544,4315971746],0x2082082086000410410410c01041041043082082082180),(505,[552476001204,1103829696674],0x10402080a2080410140),(0,[564053785462308,0x8080b08080b2],0x10402080a2080410140010402080a2080410140)]⟩,
  ⟨[0xb6a987504321,0x8a7b96241530],[(63,16113434754),(0x27c3b0dcb70bc29f,0xbcf9f0678083),(0x40220884020281,8832065585539),(0x2c162580d234380682309848b,57556057948547),(0x1c870388e0a41c0a832064487,230273),(0xf23c1e2782b0749d0e8362d81b0cc3c09c70f,6205669762),(0x320c06218090308c0a012060220c0b0014703,0)],[(8830587504654,[0,0],0),(71153357853,[1157,1152],34087104),(505,[1102229700789,1103829729570],9150187340046528),(0,[0x40100b20280b5,564053785248034],0x20820c41041882083104106010410620820c0)]⟩,
  ⟨[0x98ba67325401,0xa796b8413052],[(63,0x321afc2bc06f8084),(213133,57349899485315),(0x3c8f2cc2d2b428f,0x1d1e3c28c0638084),(92641038545601157,0x120a6cb860610084),(0x9709ca726c350b89e2ac417,5375361154),(0x7c9f0bcaf2ec29f,0xdcf9f0670183),(0x48120804080281,8832065585539),(0x83090a4260110288a284403,312193),(0x1c8724c25294262989a054990a8aa258a90e02328c887,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1152],0),(572793900,[147602,263424],0),(51306,[8623669906,2449506486],2181570816),(505,[2207646941842,552473755830],0x2082084104104200020820841041042000),(0,[282578808603298,282027718901942],0x104104200410410820820840082082100)]⟩,
  ⟨[0xab8967452301,0x7ba986154320],[(63,16113434754),(0x7c9f0f4bd0ec29f,0xbcf9f0678083),(0x48201088040281,8832065585539),(0x8f0749d2b8392e41e278b32b4bc26cb50ac70f,6205669762),(0x8301485228092241421811244a823092260703,181121),(0x1c8722c0d234152548e064992a8a90709c0c4b124cac0e0987,0)],[(8830587504654,[0,0],0),(71153357853,[1152,1157],0),(505,[4415293685906,313549455685],0x20820840082082100),(0,[0x4040404034092,70716653371717],0x1041042082082100)]⟩,
  ⟨[0x7ba986154320,0xba9687543021],[(63,16113434754),(0x7c3d0ecbb0dc29f,0xbcf9f0678083),(0x2040201008040281,8832065585539),(0xf0749d0e4b906c9b0ccb32e8350d82b2b870f,6205669762),(0x320c05018092240c044910281828412050703,181121),(0x1c0d234192640b22c312c41a26815254a30d01c04c932a8987,0)],[(8830587504654,[0,0],0),(71153357853,[1157,1155],0),(505,[552473854901,4415249481891],2181570816),(0,[0x8080b20203b5,0x40404018080a3],2181570816)]⟩,
  ⟨[0xba6897540231,0x879ab6213450],[(63,16113434754),(0x27cbb2bc3d0dc29f,0xbcf9f0678083),(0x402208a0210281,8832065585539),(0x8f0e4332ccba29c2e2b8352d4ad2f09d26c70f,6205669762),(0x320c0a22821284a8288052148c29086044703,181121),(0x1c870388e0c48d2c819264262981324c8b0b0ac2d09a294987,0)],[(8830587504654,[0,0],0),(71153357853,[1155,1152],0),(505,[4406659645603,552473788724],0x92082482180),(0,[0x40402018200a3,282027718934836],0x1041041043082082082180)]⟩],
  [],
  [0,0,0,0,0,0,0,0,0,0,0,4057,0,0,0,0,0,0,0,0,0x11503504802204c8031009014540cc42204c80332081519ee628054c925a1eacc0851420,0x1414540c802004c8032109414540cc423208c803204151dae6a0414d0a5e1ae8c4815020,0x1013430c8100441404d0c3204011040e9dae6a0414d0a5e1ae8c4815022,0x1013431108100441404d0c84204011040f9dae520414e8a461ae8dc815024,0xc12320c402004c12320c4020040d1dae6a0414d0a5e1ae8c4815026,0xd0c34048110401304d0c3204410040e99ee628054c925a1eacc0851422,0xd0c444048110401304d0c84204410040f81ee629854c925a1e94c0852c24,0x8c8330441004812320c410040c19ee628054c925a1eacc0851426,0,0,0,4057,0,0,0,0,0x11510444084022048423210d1510444084022048423210c17219ee688054d219ee688054d034,0,0,0,0xd0cc43308410048403343310cc22100c8110412a19ee688054d219ee688054d038,0xd0cc43308410048403343310cc22100c8110412a19ee688054d219ee688054d03a,0,0,0xd0cc85330801104813433214cc20044120411a19ee688054d219ee688054d03e,0,0,0,0x4803121110810048888052220c0da4ed69209c5825ed4c61a908010,0,4057,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4057,0x1010144043101010188021210c08249add028c56212c1e458e8942a,0,0,0,0,0,0,0,4057,0,0,0,0,0,0,0,0,0,0xcd0c433080110088403334310cc2100884220412a1daea484150e1daea484150c88,0xcd0c433080110088403334310cc2100884220412a1daea484150e1daea484150c8a,0x10cd0d00743430301c4120088143433421ccd0c50600481100818aa61add0c8145eea5a0550c088c,0xcd0c053320c01100884033342314cc404100884220415a1c2ea485950e1dae8c8415248e,0,0,0,0,0,0,0x88c84220840200488c8422084020040f21daea484150e1daea484150c9a,0,0,0,0x88c8452020c40200488c8452020c4020041121daea484150e1daea484150ca0,0,0x11211084484807212110484842320cc8c805323232181292cd6a420499e9d90062e48d462,0,4057,0x40041040404401001018812300c070da4a01d06d68825d6852e0d826,0,0x40400460010114400404610100140e1eea420550d8aa61ac50c815ca6,0,0,0,0,0,0,0x1514900654055148022108413210d50550550455148022108413210c1b21d96a4842d0c9daea604150cb2,0,0,0,0,0x10d0c0543442118412040143431150d1041048100413a1dad2484168e05aea49c150cb6,0,0x10d0c846434421441204014343110d10451048100413a1d96a4842d0c9daea604150cba,0,0x4cc8cc847323310cc8c42050d0805004d0cc440411126d68c99c6025e84d22d94803c,0,0x22122101c412122108848433332118813330c0ead6924dc60982e5cd46a189000c,0,4057,0x1011104021010101884211210140a225ee8d01449a1eae40d5849046,0x110110402101010188480412110140c219c4a50d6e8085ae68d51e0046,0x11010101c4404051010114888842220100b1eea1a54490c2a5a2dd484d0010,0,0,0,0,0,0,0,0,0,0xc88c8c6323212188c88c86232310c8c88c632322018c8c80523231141c0d5e46c91a029820a4e92d5c49c,0,0x2108848448408121121188484432323118c8c8453232321815868d5e42c91a12981c60a4ed464,0,4057,0x404004601001004004061010108c832310c091eda6281048d69a1ee41048d426,0,0,0,0,0,0,0,0,4057,0,0,0,0,0,0x19454456530c802420881320884256151158d545320884220480242081c9edaa2454108ea19ee508054cf0,0,0,0,0,0,0,0x4844451112100121212111c84030040f9dae610414caa421ee8d88550fc,4057,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x22323018c80c88873232322220c8c888c883222323220cd0c840734332018d0d04343343181d212c969c244da58ed41e8609090,0x3222320320c8c8880732320322224c888c8c809323222321250cd0d063432110d0c846343420181c1e2e5a884d5025a2adc84d500ce,0,0,0x484845112120188484448482111212120848484448421010d0c405434343181392c96a0244d9e9d18062ca4d45a,0,4057,0x404045010101440040060008c8c8c523232140d090e9ec415a25a005c8ea6d5064,0x10100011c4110100010204000404081010100020c14208061a69e2d14084da69e2d14084c22,0x404005104400400610011081232010082ea1a5cc0514ae9e5a04940d062,0,0,0,0,4057,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4057,0,0,0,0,0,0,0,0,4057,0,0,0,0,4057,0,0,0,0,4057,0]⟩

def a224 : Book := ⟨[
  ⟨[0xab8967452301],[(3,32897),(16513,0)],[(2058,[0],0),(25,[1152],0),(0,[147602],0)]⟩],
  [],
  [0x2100c410100c011010c0baea61d950c842ea61d950c84006,0x4100441004052ea61d950c842ea61d950c84004,0x104010008062ea61d950c842ea61d950c84002,201]⟩

def a226 : Book := ⟨[
  ⟨[0xab8967452301],[(3,32897),(16513,0)],[(2058,[0],0),(25,[1152],0),(0,[147602],0)]⟩],
  [],
  [0x481004040310409aea61d950c842ea61d950c84002,0x411008411008062ea61d950c842ea61d950c84004,0x104010008062ea61d950c842ea61d950c84006,0x100402aea61d950c842ea61d950c84008]⟩

def a326 : Book := ⟨[
  ⟨[0xab8967452301,0xba9678543012],[(2267828830596,1350615170),(19344163201,0)],[(3082,[0,0],0),(0,[147858,409746],0)]⟩,
  ⟨[0xab6789450123,0xab8967452301],[(2179205,1350631554),(65668,49281),(19346325889,0)],[(3082,[0,0],0),(33,[1154,144],0),(41,[144,1154],0),(0,[147986,147602],0)]⟩,
  ⟨[0xab6987450321],[(68803494276,1350615170),(17230233985,0)],[(3082,[0],0),(0,[49312],0)]⟩,
  ⟨[0xab8967452301],[(8,0x810102080a1c084),(4,1350615170),(82053,98433),(32898,541081730),(16513,0)],[(3082,[0],0),(41,[1154],0),(33,[144],0),(0,[147602],0)]⟩],
  [],
  [0x80c80062110104404440710110101c0440411081a219eea480550e1dae688414d01a,977,0xc4084120840404000810001140400046010100181f2619eacc805159eea2405508c14,0x2010c402101010184043101010119a6a1ec0d0855a6a1ec0d085408,0x21088020101014404040601011013aa61add0c8145eea5a0550c0808,977,0x448431101100004051040eaea619d50c806ea619d50c80412,977,0x10484404110110410100c0ca19ee688054d219ee688054d00a,0x41010841010806219eae480514de1ae684814d004,0x100800030000100a2ea61d950c842ea61d950c84002,201]⟩

def a236 : Book := ⟨[
  ⟨[0x9ba687354021],[(7,1885438082),(50430211,32897),(16810241,0)],[(526347,[0],0),(5146,[1155],0),(57,[32928],0),(0,[18907299],0)]⟩,
  ⟨[0xa9b768435102,0xb9a867534201],[(7,1885438082),(50413827,32897),(18891009,0)],[(526347,[0,0],0),(5146,[1155,1152],0),(57,[278928,147602],532608),(0,[33718675,67272850],69810528384)]⟩],
  [],
  [0xc843104040311011001101110122a619ed0c8055aea5e0150c480e,0x10488431000c410100100ca19eae480514de1ae684814d006,0x1008000040000c0a1a62de80c94521aa5ec810c5402,461,0x4208d084401000101c40404101000102040404000810001010202aa619eacc805159eea2405508c16,0xc822210c4004046100101404044101010192ea619d50c806ea619d50c8040c,0x84c32200c04210010140400406010110171eae2585148c269e2d8d0494010,0x204840310404044101010180fadaa61d410c86e61da94c841008,461,0x421040110080621ae9e481504e61ade8c8145004]⟩

end Twelve

namespace Twelve
open Pool
set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check2312 : a2312.checked p23d12 [1,2,4] 0 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge2312 : checkList 0 0 (sift z23d12) a3312.lower false (a2312.raw p23d12) a2312.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check3312 : a3312.checked p33d12 [1,3,9] 0 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge3312 : checkList 0 0 (sift z33d12) a4312.lower false (a3312.raw p33d12) a3312.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check4312 : a4312.checked p43d12 [1,2,4,8,16,32] 12 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge4312 : checkList 12 4 (fun _ => true) (a4312.reps p43d12) true (a4312.raw p43d12) a4312.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem num4312 : (a4312.reps p43d12).length = 29 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check2412 : a2412.checked p24d12 [1,2,4,8] 0 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge2412 : checkList 0 0 (sift z24d12) a3412.lower false (a2412.raw p24d12) a2412.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check3412 : a3412.checked p34d12 [1,3,9,27] 12 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge3412 : checkList 12 3 (fun _ => true) (a3412.reps p34d12) true (a3412.raw p34d12) a3412.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem num3412 : (a3412.reps p34d12).length = 73 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check2612 : a2612.checked p26d12 [1,2,4,8,16,32] 12 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge2612 : checkList 12 2 (fun _ => true) (a2612.reps p26d12) true (a2612.raw p26d12) a2612.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem num2612 : (a2612.reps p26d12).length = 182 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check224 : a224.checked p22d4 [1,2] 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge224 : checkList 4 2 (sift z14d4) a2412.lower false (a224.raw p22d4) a224.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check226 : a226.checked p22d6 [1,2] 0 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge226 : checkList 0 0 (sift z22d6) a326.lower false (a226.raw p22d6) a226.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check326 : a326.checked p32d6 [1,3] 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge326 : checkList 6 2 (sift z16d6) a2612.lower false (a326.raw p32d6) a326.tags = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem check236 : a236.checked p23d6 [1,2,4] 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 80000000 in
theorem merge236 : checkList 6 2 (sift z16d6) a2612.lower false (a236.raw p23d6) a236.tags = true := by decide +kernel

end Twelve

namespace Twelve

open Equiv Subgroup OMA.S_oeis_a002106 Prim

/-! ## Repeated actions and blocks of equal size -/

variable {n : ℕ} [NeZero n]

lemma short_n (h : n ∣ 12) : n ≤ 12 := Nat.le_of_dvd (by decide) h

def grid (h : n ∣ 12) : X ≃ Fin (12/n) × Fin n :=
  (finCongr (Nat.div_mul_cancel h).symm).trans finProdFinEquiv.symm

def diag (h : n ∣ 12) : Sym n →* P where
  toFun g := ((grid h).trans (Equiv.prodCongr (Equiv.refl _) g)).trans (grid h).symm
  map_one' := by ext x; simp
  map_mul' g u := by ext x; simp [Perm.mul_apply]; rfl

lemma diag_val (h : n ∣ 12) (g : Sym n) (x : X) :
    (diag h g x).val = (g (Fin.ofNat n x.val)).val + n * (x.val / n) := by rfl

lemma diag_mod (h : n ∣ 12) (g : Sym n) (x : X) :
    (diag h g x).val % n = (g (Fin.ofNat n x.val)).val := by
  rw [diag_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Fin.isLt _)]

lemma diag_pt (h : n ∣ 12) (g : Sym n) (x : Fin n) :
    (diag h g (pt x.val)).val = (g x).val := by
  rw [diag_val,val_pt (lt_of_lt_of_le x.isLt (short_n h)),Nat.div_eq_of_lt x.isLt,
    Nat.mul_zero,Nat.add_zero,show Fin.ofNat n x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)]

lemma diag_inj (h : n ∣ 12) : Function.Injective (diag h) := by
  intro g f he
  apply Perm.ext
  intro x
  exact Fin.ext (by rw [← diag_pt h,← diag_pt h f,he])

lemma diag_full (h : 12 ∣ 12) (g : P) : diag h g = g := by
  apply Perm.ext
  intro x
  apply Fin.ext
  rw [diag_val,Nat.div_eq_of_lt x.isLt,Nat.mul_zero,Nat.add_zero]
  exact congrArg (fun i => (g i).val) (Fin.ext (Nat.mod_eq_of_lt x.isLt))

lemma diag_range (h : n ∣ 12) : ∀ u ∈ (diag h).range, ∀ x : X,
    x.val < n → (u x).val < n := by
  rintro _ ⟨g,rfl⟩ x hx
  rw [diag_val,Nat.div_eq_of_lt hx,Nat.mul_zero,Nat.add_zero]
  exact Fin.isLt _

def diagTest (n a : ℕ) :=
  pts.all (fun i => atD a i == atD a (i%n)%n + n*(i/n))

lemma diag_test (h : n ∣ 12) {u : P} (hu : diagTest n (enc u)) : u ∈ (diag h).range := by
  let f := fun i : Fin n => Fin.ofNat n (u (pt i.val)).val
  have eq (x : X) : (u x).val = (f (Fin.ofNat n x.val)).val + n*(x.val/n) := by
    have ht := beq_iff_eq.mp (List.all_eq_true.mp hu x.val (mem_pts.mpr x.isLt))
    rw [img,digit u (lt_of_lt_of_le (Nat.mod_lt _ (NeZero.pos n)) (short_n h))] at ht
    exact ht
  have ef (x : Fin n) : (u (pt x.val)).val = (f x).val := by
    rw [eq,val_pt (lt_of_lt_of_le x.isLt (short_n h)),Nat.div_eq_of_lt x.isLt,
      Nat.mul_zero,Nat.add_zero,show Fin.ofNat n x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)]
  have hi : Function.Injective f := by
    intro x y he
    have ht := u.injective (show u (pt x.val) = u (pt y.val) from Fin.ext (by rw [ef,ef,he]))
    apply Fin.ext
    simpa only [val_pt (lt_of_lt_of_le x.isLt (short_n h)),
      val_pt (lt_of_lt_of_le y.isLt (short_n h))] using congrArg Fin.val ht
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),?_⟩
  apply Perm.ext
  intro x
  exact Fin.ext ((diag_val h _ x).trans (eq x).symm)

lemma diag_chain {z : Chain} (h : n ∣ 12) (hz : valid z)
    (ht : (gens z).all (diagTest n) && size z == n.factorial) : grp z = (diag h).range := by
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  apply eq_of_le_of_card_ge (span_le fun _ hx => diag_test h (List.all_eq_true.mp ht.1 _ hx))
  have he : Nat.card (diag h).range = Nat.card (Sym n) :=
    (Nat.card_congr (MonoidHom.ofInjective (diag_inj h)).toEquiv).symm
  change Nat.card (diag h).range ≤ Nat.card (grp z)
  rw [he,(valid_sound hz).card,ht.2,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

lemma diag_trans {G : Groups n} (h : n ∣ 12) (ht : Across n (G.map (diag h))) :
    TransitiveSubgroup n G := by
  have most (i : Fin n) : ∃ u ∈ G, u 0 = i := by
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := ht _ i.isLt
    rw [diag_mod] at he
    exact ⟨u,hu,Fin.ext he⟩
  intro x y
  obtain ⟨g,hg,rfl⟩ := most x
  obtain ⟨u,hu,rfl⟩ := most y
  exact ⟨u*g⁻¹,G.mul_mem hu (G.inv_mem hg),by simp⟩

lemma diag_eq {H : GP} (h : n ∣ 12) (hl : H ≤ (diag h).range) :
    (H.comap (diag h)).map (diag h) = H := by
  rw [map_comap_eq,inf_of_le_right hl]

lemma diag_conj (h : n ∣ 12) (G : Groups n) (v : Sym n) :
    (G.map (diag h)).map (MulAut.conj (diag h v)) = (G.map (MulAut.conj v)).map (diag h) := by
  rw [map_map,map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end Twelve

namespace Twelve

open Equiv Subgroup Prim

def Respects {n : ℕ} (b : ℕ) (g : Sym n) :=
  ∀ x y, x.val % b = y.val % b → (g x).val % b = (g y).val % b

namespace Blocks

variable {k b : ℕ} [NeZero k] [NeZero b]

def pair (i : Fin k) (j : Fin b) : Fin (k*b) := finProdFinEquiv (i,j)

def outer (g : Sym (k*b)) (j : Fin b) : Fin b := (finProdFinEquiv.symm (g (pair 0 j))).2
def inner (g : Sym (k*b)) (j : Fin b) (i : Fin k) : Fin k :=
  (finProdFinEquiv.symm (g (pair i j))).1

lemma proj (i : Fin k) (j : Fin b) : (pair i j).val % b = j.val :=
  congrArg (fun z : Fin k × Fin b => z.2.val) (finProdFinEquiv.symm_apply_apply (i,j))

lemma outer_eq {g : Sym (k*b)} (h : Respects b g) (i : Fin k) (j : Fin b) :
    (finProdFinEquiv.symm (g (pair i j))).2 = outer g j :=
  Fin.ext (h _ _ (by rw [proj,proj]))

lemma inner_bij {g : Sym (k*b)} (h : Respects b g) (j : Fin b) :
    Function.Bijective (inner g j) := by
  apply Finite.injective_iff_bijective.mp
  intro i t he
  have ha : g (pair i j) = g (pair t j) :=
    finProdFinEquiv.symm.injective (Prod.ext he ((outer_eq h i j).trans (outer_eq h t j).symm))
  exact congrArg Prod.fst (finProdFinEquiv.injective (g.injective ha))

lemma outer_bij {g : Sym (k*b)} (h : Respects b g) :
    Function.Bijective (outer g) := by
  apply Finite.surjective_iff_bijective.mp
  intro j
  obtain ⟨x,hx⟩ := g.surjective (pair 0 j)
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective x
  refine ⟨t,(outer_eq h i t).symm.trans ?_⟩
  change (finProdFinEquiv.symm (g (finProdFinEquiv (i,t)))).2 = j
  rw [hx]
  exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (0,j))

lemma wreath_bound (k b : ℕ) [NeZero k] [NeZero b] :
    Nat.card {g : Sym (k*b) // Respects b g} ≤ b.factorial * k.factorial ^ b := by
  let f : {g : Sym (k*b) // Respects b g} → Sym b × (Fin b → Sym k) :=
    fun g => (Equiv.ofBijective _ (outer_bij g.2),fun j => Equiv.ofBijective _ (inner_bij g.2 j))
  have hi : Function.Injective f := by
    intro g u he
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
    apply finProdFinEquiv.symm.injective
    apply Prod.ext
    · exact congrArg (fun z : Sym b × (Fin b → Sym k) => z.2 j i) he
    · exact (outer_eq g.2 i j).trans ((congrArg
        (fun z : Sym b × (Fin b → Sym k) => z.1 j) he).trans (outer_eq u.2 i j).symm)
  apply (Nat.card_le_card_of_injective f hi).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  simp only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,le_refl]

end Blocks

variable {n : ℕ} [NeZero n]

def blockTest (n b a : ℕ) :=
  diagTest n a && (List.range n).all (fun i => (List.range n).all (fun j =>
      i%b != j%b || atD a i % b == atD a j % b))

lemma blocks_test {b : ℕ} (h : n ∣ 12) {z : Chain} (ht : (gens z).all (blockTest n b)) :
    ∀ u ∈ grp z, ∃ g : Sym n, Respects b g ∧ diag h g = u := by
  intro u hu
  refine span_induct (gs := gens z) (m := fun u => ∃ g : Sym n, Respects b g ∧ diag h g = u)
    hu ⟨1,fun _ _ h => h,map_one _⟩ ?_
  rintro p hp y ⟨g,hg,rfl⟩
  have hc := List.all_eq_true.mp ht _ hp
  simp only [blockTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at hc
  obtain ⟨r,rfl⟩ := diag_test h hc.1
  refine ⟨r*g,?_,map_mul _ _ _⟩
  intro i j he
  have hx := (hc.2 _ (g i).isLt _ (g j).isLt).resolve_left (not_not.mpr (hg i j he))
  rw [digit _ (lt_of_lt_of_le (g i).isLt (short_n h)),digit _ (lt_of_lt_of_le (g j).isLt (short_n h)),
    diag_pt,diag_pt] at hx
  exact hx

lemma wreath_exact {k b : ℕ} [NeZero k] [NeZero b] (h : k*b ∣ 12) {z : Chain} (hv : valid z)
    (ht : ((gens z).all (blockTest (k*b) b) && size z == b.factorial * k.factorial ^ b) = true)
    (g : Sym (k*b)) (hg : Respects b g) : diag h g ∈ grp z := by
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  let R := {g : Sym (k*b) // Respects b g}
  have hh (x : grp z) : ∃ u : R, diag h u.1 = x.1 := by
    obtain ⟨u,hu,he⟩ := blocks_test h ht.1 _ x.2
    exact ⟨⟨u,hu⟩,he⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (by rw [← hf,← hf y,he])
  have hc : Nat.card (grp z) = Nat.card R := by
    refine le_antisymm (Nat.card_le_card_of_injective f hi) ?_
    rw [(valid_sound hv).card,ht.2]
    exact Blocks.wreath_bound _ _
  obtain ⟨x,hx⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 ⟨g,hg⟩
  have he := hf x
  rw [hx] at he
  exact he.symm ▸ x.2

end Twelve

namespace Twelve

open MulAction Equiv Subgroup OMA.S_oeis_a002106 Prim
open scoped Pointwise

variable {n : ℕ} {G : Groups n}

lemma pretrans (ht : TransitiveSubgroup n G) : IsPretransitive G (Fin n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p,hp,he⟩ := ht x y
  exact ⟨⟨p,hp⟩,he⟩

def MinSize (G : Groups n) (k : ℕ) :=
  ∀ B : Set (Fin n), IsBlock G B → 1 < B.ncard → k ≤ B.ncard

theorem split_blocks (ht : TransitiveSubgroup n G) :
    IsPreprimitive G (Fin n) ∨ ∃ B : Set (Fin n),
      IsBlock G B ∧ 1 < B.ncard ∧ B.ncard < n ∧ B.ncard ∣ n ∧ MinSize G B.ncard := by
  classical
  have := pretrans ht
  let L := Finset.univ.filter (fun B : Set (Fin n) => IsBlock G B ∧ 1 < B.ncard)
  by_cases h : ∃ B ∈ L, Set.ncard B < n
  · right
    obtain ⟨C,hC,hcn⟩ := h
    obtain ⟨B,hB,hm⟩ := Finset.exists_min_image L Set.ncard ⟨C,hC⟩
    obtain ⟨hb,hp⟩ := (Finset.mem_filter.mp hB).2
    have hh := hb.ncard_dvd_card ((Set.ncard_pos (Set.toFinite B)).mp (by omega))
    rw [Nat.card_fin] at hh
    exact ⟨B,hb,hp,lt_of_le_of_lt (hm _ hC) hcn,hh,fun D hd he =>
      hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,he⟩)⟩
  · left
    refine { toIsPretransitive := pretrans ht, isTrivialBlock_of_isBlock := ?_ }
    intro B hb
    by_cases ho : B.ncard ≤ 1
    · exact Or.inl (Set.ncard_le_one_iff_subsingleton.mp ho)
    right
    by_contra he
    exact h ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,not_le.mp ho⟩,
      by simpa using Set.ncard_lt_card he⟩

/-- Relabel the translates of a block as the fibers of reduction modulo b. -/
lemma relabel {k b : ℕ} [NeZero k] [NeZero b] {G : Groups (k*b)}
    (ht : TransitiveSubgroup (k*b) G) {B : Set (Fin (k*b))}
    (hb : IsBlock G B) (hc : B.ncard = k) :
    ∃ g : Sym (k*b), ∀ u : Sym (k*b), u ∈ G.map (MulAut.conj g) → Respects b u := by
  classical
  have := pretrans ht
  have hne : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (hc.symm ▸ NeZero.pos k)
  let Y := ↥(orbit G B)
  have hY : Nat.card Y = b := by
    have h := hb.ncard_block_mul_ncard_orbit_eq hne
    rw [hc,Nat.card_fin] at h
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos k) h
  obtain ⟨e⟩ := Finite.card_eq.mp (hY.trans (Nat.card_fin b).symm)
  have cover (x : Fin (k*b)) : ∃ y : Y, x ∈ y.val := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨u,rfl⟩ := exists_smul_eq G a x
    exact ⟨⟨u • B,mem_orbit _ _⟩,⟨a,ha,rfl⟩⟩
  choose f hf using cover
  have same (x : Fin (k*b)) (y : Y) : f x = y ↔ x ∈ y.val := by
    refine ⟨fun h => h ▸ hf x,fun h => Subtype.ext ?_⟩
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (f x).2
    obtain ⟨u,hu⟩ := mem_orbit_iff.mp y.2
    rw [← hg,← hu]
    exact hb.smul_eq_smul_of_nonempty ⟨x,hg.symm ▸ hf x,hu.symm ▸ h⟩
  have hcard (y : Y) : Nat.card {x // f x = y} = Nat.card (Fin k) := by
    change Nat.card {x | f x = y} = _
    rw [show {x | f x = y} = y.val from Set.ext (fun x => same x y)]
    obtain ⟨u,hu⟩ := mem_orbit_iff.mp y.2
    rw [Nat.card_coe_set_eq,← hu,Set.ncard_smul_set,hc,Nat.card_fin]
  let t := fun y => Classical.choice (Finite.card_eq.mp (hcard y))
  let g : Sym (k*b) := (sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight t).trans ((Equiv.sigmaEquivProd Y (Fin k)).trans
      ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv))))
  have res (x : Fin (k*b)) : (g x).val % b = (e (f x)).val :=
    Blocks.proj (t (f x) ⟨x,rfl⟩) (e (f x))
  refine ⟨g,?_⟩
  rintro u ⟨p,hp,rfl⟩ x y
  obtain ⟨x,rfl⟩ := g.surjective x
  obtain ⟨y,rfl⟩ := g.surjective y
  intro h
  rw [res,res] at h
  have hy := e.injective (Fin.ext h)
  have hxy : p x ∈ (⟨p,hp⟩ : G) • (f x).val := ⟨x,hf x,rfl⟩
  have hyy : p y ∈ (⟨p,hp⟩ : G) • (f x).val := ⟨y,(same y _).mp hy.symm,rfl⟩
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp (f x).2
  let z : Y := ⟨(⟨p,hp⟩ : G) • (f x).val, by rw [← ha,← mul_smul]; exact mem_orbit _ _⟩
  change ((g*p*g⁻¹) (g x)).val % b = ((g*p*g⁻¹) (g y)).val % b
  change (g (p (g⁻¹ (g x)))).val % b = (g (p (g⁻¹ (g y)))).val % b
  rw [show g⁻¹ (g x) = x by simp,show g⁻¹ (g y) = y by simp]
  rw [res,res,(same (p x) z).mpr hxy,(same (p y) z).mpr hyy]

lemma clear_twelve {G : GP} {k : ℕ} (ht : TransitiveSubgroup 12 G) (hm : MinSize G k) :
    Clear 12 k G := by
  classical
  refine ⟨fun x y _ _ => ht x y,?_⟩
  intro c hs x hx
  let B := {y | c y = c x}
  have hb : IsBlock G B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    intro g z hz hz'
    change c z = c x at hz
    change c (g.val z) = c x at hz'
    ext t
    obtain ⟨t,rfl⟩ := MulAction.surjective g t
    rw [Set.smul_mem_smul_set_iff]
    change c t = c x ↔ c (g.val t) = c x
    constructor
    · exact fun h => (hs g.val g.2 t z (h.trans hz.symm)).trans hz'
    · intro h
      have h' := hs _ (G.inv_mem g.2) _ _ (h.trans hz'.symm)
      simpa using h'.trans (by simpa using hz : c (g.val⁻¹ (g.val z)) = c x)
  have he : B.ncard = count c x := by simp [B,count,Set.ncard_eq_toFinset_card']
  rw [← he] at hx ⊢
  exact hm B hb hx

end Twelve

namespace Twelve
open Equiv MulAction Subgroup Prim OMA.S_oeis_a002106

namespace Small6
def rest : Finset (Fin 6) := Finset.univ.erase 0

theorem mem_rest {x : (Fin 6)} : x ∈ rest ↔ x ≠ 0 := by simp [rest]

theorem rest_card : rest.card = 5 := by decide

noncomputable def d (G : (Groups 6)) (y : (Fin 6)) := (stabilizer G y).relIndex (stabilizer G (0 : (Fin 6)))

noncomputable def block (G : (Groups 6)) (y : (Fin 6)) : Finset (Fin 6) := by
  classical
  exact (orbit (stabilizer G (0 : (Fin 6))) y).toFinset

variable (G : (Groups 6))

theorem mem_block {x y : (Fin 6)} :
    x ∈ block G y ↔ x ∈ orbit (stabilizer G (0 : (Fin 6))) y := by
  classical
  simp [block]

theorem belongs (x : (Fin 6)) : x ∈ block G x := (mem_block G).mpr (mem_orbit_self _)

theorem block_eq {x y : (Fin 6)} (h : x ∈ block G y) : block G x = block G y := by
  have he := orbit_eq_iff.mpr ((mem_block G).mp h)
  exact Finset.ext fun i => by rw [mem_block, mem_block, he]

theorem block_disj {x y : (Fin 6)} (h : x ∉ block G y) : Disjoint (block G x) (block G y) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hx hy
  have e := (block_eq G hx).symm.trans (block_eq G hy)
  exact h (e ▸ belongs G x)

theorem inside {x : (Fin 6)} (hx : x ∈ rest) : block G x ⊆ rest := by
  intro y hy
  apply mem_rest.mpr
  rintro rfl
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp ((mem_block G).mp hy)
  have h0 : g • (0 : (Fin 6)) = 0 := g.property
  exact (mem_rest.mp hx) (MulAction.injective g (hg.trans h0.symm))

theorem card_block (x : (Fin 6)) : (block G x).card = d G x := by
  classical
  have he : (stabilizer G x).subgroupOf (stabilizer G (0 : (Fin 6))) =
      stabilizer (stabilizer G (0 : (Fin 6))) x := by ext; rfl
  rw [d, relIndex, he, index_stabilizer, Set.ncard_eq_toFinset_card']
  rfl

theorem bounds (x : (Fin 6)) : 0 < d G x ∧ d G x < 6 := by
  rw [← card_block]
  refine ⟨Finset.card_pos.mpr ⟨x,belongs G _⟩,?_⟩
  by_cases h : x = 0
  · rw [card_block,h,d,relIndex_eq_one.mpr le_rfl]; decide
  · have := Finset.card_le_card (inside G (mem_rest.mpr h))
    rw [rest_card] at this
    omega

theorem divides (s : Finset (Fin 6)) (k : ℕ)
    (h : ∀ x ∈ s, block G x ⊆ s ∧ k ∣ d G x) : k ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    obtain ⟨hs,hd⟩ := h x hx
    rw [← Finset.card_sdiff_add_card_eq_card hs,card_block]
    apply dvd_add _ hd
    apply ih _ (Finset.sdiff_ssubset hs ⟨x,belongs G x⟩)
    intro y hy
    obtain ⟨hy,ne⟩ := Finset.mem_sdiff.mp hy
    have hd' := Finset.disjoint_left.mp (block_disj G ne)
    exact ⟨fun z hz => Finset.mem_sdiff.mpr ⟨(h y hy).1 hz,hd' hz⟩,(h y hy).2⟩

theorem room {z : (Fin 6)} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y)
    (y : (Fin 6)) : d G y = 1 ∨ d G y = d G z ∨
      (d G z < d G y ∧ (d G z + d G y = 5 ∨ 2*d G z + d G y ≤ 5)) := by
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy,d]; exact relIndex_eq_one.mpr le_rfl)
  have hy' := mem_rest.mpr hy
  by_cases he : d G y = d G z
  · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr ⟨lt_of_le_of_ne (hm y hy') (Ne.symm he),?_⟩)
  have hdis : y ∉ block G z := by
    intro h
    exact he (by rw [← card_block, ← card_block, block_eq G h])
  let U := block G z ∪ block G y
  have hs : U ⊆ rest := Finset.union_subset (inside G hz) (inside G hy')
  have hc : U.card = d G z + d G y := by
    unfold U
    rw [Finset.card_union_of_disjoint (block_disj G hdis).symm,
      card_block, card_block]
  have eq := Finset.card_sdiff_add_card_eq_card hs
  rw [rest_card, hc] at eq
  rcases (rest \ U).eq_empty_or_nonempty with hn | ⟨x,hx⟩
  · rw [hn,Finset.card_empty] at eq
    omega
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hx
  have hzx := block_disj G (show x ∉ block G z from fun h => hn (Finset.mem_union_left _ h))
  have hyx := block_disj G (show x ∉ block G y from fun h => hn (Finset.mem_union_right _ h))
  have he' : block G x ⊆ rest \ U := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨inside G hr ht,fun h => ?_⟩
    exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hzx ht)
      (Finset.disjoint_left.mp hyx ht)
  have hle := Finset.card_le_card he'
  rw [card_block] at hle
  have := hm x hr
  omega

/-- A change of the marked pair can only introduce an index at most d(z). -/
theorem pair (z : (Fin 6)) (g : G) :
    ∃ k, 0 < k ∧ k ≤ d G z ∧ d G (g • z) ∣ k * d G (g • (0 : (Fin 6))) := by
  let B := stabilizer G (g • z)
  let C := stabilizer G (g • (0 : (Fin 6)))
  let L := stabilizer G (0 : (Fin 6))
  have eq : B.relIndex C = d G z := by
    unfold B C d
    rw [stabilizer_smul_eq_stabilizer_map_conj,
      stabilizer_smul_eq_stabilizer_map_conj, relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  have ne : B.relIndex C ≠ 0 := eq.symm ▸ (bounds G z).1.ne'
  refine ⟨B.relIndex (C ⊓ L), Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := B.subgroupOf (C ⊓ L))), ?_, ?_⟩
  · rw [← eq]
    exact relIndex_le_of_le_right (H := B) inf_le_left ne
  · change B.relIndex L ∣ B.relIndex (C ⊓ L) * C.relIndex L
    rw [relIndex_inf_mul_relIndex]
    exact relIndex_dvd_of_le_left L inf_le_left

def allowed (m n : ℕ) : Prop := n = 1 ∨ n = m ∨ (m = 2 ∧ (n = 4 ∨ n = 8))

instance (m n : ℕ) : Decidable (allowed m n) := by unfold allowed; infer_instance

set_option maxHeartbeats 3000000 in
theorem arithmetic : ∀ m i j k : Fin 6, 0 < m.val → allowed m.val i.val →
    (j.val = 1 ∨ j.val = m.val ∨ (m.val < j.val ∧
      (m.val + j.val = 5 ∨ 2*m.val + j.val ≤ 5))) →
    0 < k.val → k.val ≤ m.val → j.val ∣ k.val*i.val → 0 < i.val → allowed m.val j.val := by
  decide +kernel

variable [IsPreprimitive G (Fin 6)]

theorem propagate {z : (Fin 6)} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y) (x : (Fin 6)) :
    allowed (d G z) (d G x) := by
  let H := stabilizer G (0 : (Fin 6))
  obtain ⟨a,ha⟩ := exists_smul_eq G (0 : (Fin 6)) z
  let S := (H : Set G) ∪ {a}
  have hfull : Subgroup.closure S = ⊤ := by
    apply (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : (Fin 6))).2
    refine lt_of_le_not_ge (fun g hg => Subgroup.subset_closure (Or.inl hg)) ?_
    intro h
    have h0 : a • (0 : (Fin 6)) = 0 := h (Subgroup.subset_closure (Or.inr rfl))
    exact mem_rest.mp hz (ha.symm.trans h0)
  have hfull' : Submonoid.closure S = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hfull]
    rfl
  obtain ⟨g,rfl⟩ := exists_smul_eq G (0 : (Fin 6)) x
  refine Submonoid.induction_of_closure_eq_top_right
    (motive := fun f : G => allowed (d G z) (d G (f • (0 : (Fin 6))))) hfull' g ?_ ?_
  · rw [one_smul]
    exact Or.inl (relIndex_eq_one.mpr le_rfl)
  · intro f b hb ih
    rw [mul_smul]
    rcases hb with hb | hb
    · rw [show b • (0 : (Fin 6)) = 0 from hb]
      exact ih
    · have : b = a := hb
      rw [this,ha]
      obtain ⟨k,hk,hle,hd⟩ := pair G z f
      exact arithmetic ⟨_,(bounds G z).2⟩ ⟨_,(bounds G (f • (0 : (Fin 6)))).2⟩
        ⟨_,(bounds G (f • z)).2⟩ ⟨k,lt_of_le_of_lt hle (bounds G z).2⟩
        (bounds G z).1 ih (room G hz hm _) hk hle hd (bounds G _).1

theorem nonregular (h : ∀ x, d G x = 1) : False := by
  have hb : stabilizer G (0 : (Fin 6)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact Perm.ext fun x => (show stabilizer G (0 : (Fin 6)) ≤ stabilizer G x from
      relIndex_eq_one.mp (h x)) hg
  have hc := (stabilizer G (0 : (Fin 6))).card_mul_index
  rw [index_stabilizer_of_transitive, Nat.card_fin, hb, card_bot, one_mul] at hc
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [← hc]; decide)
  have hm := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : (Fin 6))
  rw [hb] at hm
  have hs : Nat.card (zpowers g) = 2 := (Nat.card_zpowers _).trans hg
  have ht : zpowers g = ⊤ := hm.2 _ (bot_lt_iff_ne_bot.mpr (by
    intro e
    rw [e,card_bot] at hs
    omega))
  rw [ht,card_top] at hs
  omega

theorem special : ∃ z ∈ rest, d G z = 5 := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image rest (d G) (Finset.card_pos.mp (by rw [rest_card]; decide))
  have hp := propagate G hz hm
  have h1 : d G z ≠ 1 := by
    intro h
    apply nonregular G
    intro x
    have hx := hp x
    unfold allowed at hx
    omega
  have hd : d G z ∣ rest.card := by
    apply divides G
    intro x hx
    refine ⟨inside G hx,?_⟩
    have h := hm x hx
    have h₀ := (bounds G z).1
    rcases hp x with e | e | ⟨e,f⟩
    · omega
    · rw [e]
    · rw [e]
      rcases f with f | f <;> rw [f] <;> decide
  rw [rest_card] at hd
  exact ⟨z,hz,((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left h1⟩

theorem stabilizer_special : 5 ∣ Nat.card (stabilizer G (0 : (Fin 6))) := by
  obtain ⟨z,_,hz⟩ := special G
  have h : d G z ∣ Nat.card (stabilizer G (0 : (Fin 6))) := relIndex_dvd_card _ _
  exact dvd_trans (dvd_of_eq hz.symm) h

end Small6

namespace Small4
def rest : Finset (Fin 4) := Finset.univ.erase 0

theorem mem_rest {x : (Fin 4)} : x ∈ rest ↔ x ≠ 0 := by simp [rest]

theorem rest_card : rest.card = 3 := by decide

noncomputable def d (G : (Groups 4)) (y : (Fin 4)) := (stabilizer G y).relIndex (stabilizer G (0 : (Fin 4)))

noncomputable def block (G : (Groups 4)) (y : (Fin 4)) : Finset (Fin 4) := by
  classical
  exact (orbit (stabilizer G (0 : (Fin 4))) y).toFinset

variable (G : (Groups 4))

theorem mem_block {x y : (Fin 4)} :
    x ∈ block G y ↔ x ∈ orbit (stabilizer G (0 : (Fin 4))) y := by
  classical
  simp [block]

theorem belongs (x : (Fin 4)) : x ∈ block G x := (mem_block G).mpr (mem_orbit_self _)

theorem block_eq {x y : (Fin 4)} (h : x ∈ block G y) : block G x = block G y := by
  have he := orbit_eq_iff.mpr ((mem_block G).mp h)
  exact Finset.ext fun i => by rw [mem_block, mem_block, he]

theorem block_disj {x y : (Fin 4)} (h : x ∉ block G y) : Disjoint (block G x) (block G y) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hx hy
  have e := (block_eq G hx).symm.trans (block_eq G hy)
  exact h (e ▸ belongs G x)

theorem inside {x : (Fin 4)} (hx : x ∈ rest) : block G x ⊆ rest := by
  intro y hy
  apply mem_rest.mpr
  rintro rfl
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp ((mem_block G).mp hy)
  have h0 : g • (0 : (Fin 4)) = 0 := g.property
  exact (mem_rest.mp hx) (MulAction.injective g (hg.trans h0.symm))

theorem card_block (x : (Fin 4)) : (block G x).card = d G x := by
  classical
  have he : (stabilizer G x).subgroupOf (stabilizer G (0 : (Fin 4))) =
      stabilizer (stabilizer G (0 : (Fin 4))) x := by ext; rfl
  rw [d, relIndex, he, index_stabilizer, Set.ncard_eq_toFinset_card']
  rfl

theorem bounds (x : (Fin 4)) : 0 < d G x ∧ d G x < 4 := by
  rw [← card_block]
  refine ⟨Finset.card_pos.mpr ⟨x,belongs G _⟩,?_⟩
  by_cases h : x = 0
  · rw [card_block,h,d,relIndex_eq_one.mpr le_rfl]; decide
  · have := Finset.card_le_card (inside G (mem_rest.mpr h))
    rw [rest_card] at this
    omega

theorem divides (s : Finset (Fin 4)) (k : ℕ)
    (h : ∀ x ∈ s, block G x ⊆ s ∧ k ∣ d G x) : k ∣ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    obtain ⟨hs,hd⟩ := h x hx
    rw [← Finset.card_sdiff_add_card_eq_card hs,card_block]
    apply dvd_add _ hd
    apply ih _ (Finset.sdiff_ssubset hs ⟨x,belongs G x⟩)
    intro y hy
    obtain ⟨hy,ne⟩ := Finset.mem_sdiff.mp hy
    have hd' := Finset.disjoint_left.mp (block_disj G ne)
    exact ⟨fun z hz => Finset.mem_sdiff.mpr ⟨(h y hy).1 hz,hd' hz⟩,(h y hy).2⟩

theorem room {z : (Fin 4)} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y)
    (y : (Fin 4)) : d G y = 1 ∨ d G y = d G z ∨
      (d G z < d G y ∧ (d G z + d G y = 3 ∨ 2*d G z + d G y ≤ 3)) := by
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy,d]; exact relIndex_eq_one.mpr le_rfl)
  have hy' := mem_rest.mpr hy
  by_cases he : d G y = d G z
  · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr ⟨lt_of_le_of_ne (hm y hy') (Ne.symm he),?_⟩)
  have hdis : y ∉ block G z := by
    intro h
    exact he (by rw [← card_block, ← card_block, block_eq G h])
  let U := block G z ∪ block G y
  have hs : U ⊆ rest := Finset.union_subset (inside G hz) (inside G hy')
  have hc : U.card = d G z + d G y := by
    unfold U
    rw [Finset.card_union_of_disjoint (block_disj G hdis).symm,
      card_block, card_block]
  have eq := Finset.card_sdiff_add_card_eq_card hs
  rw [rest_card, hc] at eq
  rcases (rest \ U).eq_empty_or_nonempty with hn | ⟨x,hx⟩
  · rw [hn,Finset.card_empty] at eq
    omega
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hx
  have hzx := block_disj G (show x ∉ block G z from fun h => hn (Finset.mem_union_left _ h))
  have hyx := block_disj G (show x ∉ block G y from fun h => hn (Finset.mem_union_right _ h))
  have he' : block G x ⊆ rest \ U := by
    intro t ht
    refine Finset.mem_sdiff.mpr ⟨inside G hr ht,fun h => ?_⟩
    exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hzx ht)
      (Finset.disjoint_left.mp hyx ht)
  have hle := Finset.card_le_card he'
  rw [card_block] at hle
  have := hm x hr
  omega

/-- A change of the marked pair can only introduce an index at most d(z). -/
theorem pair (z : (Fin 4)) (g : G) :
    ∃ k, 0 < k ∧ k ≤ d G z ∧ d G (g • z) ∣ k * d G (g • (0 : (Fin 4))) := by
  let B := stabilizer G (g • z)
  let C := stabilizer G (g • (0 : (Fin 4)))
  let L := stabilizer G (0 : (Fin 4))
  have eq : B.relIndex C = d G z := by
    unfold B C d
    rw [stabilizer_smul_eq_stabilizer_map_conj,
      stabilizer_smul_eq_stabilizer_map_conj, relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
  have ne : B.relIndex C ≠ 0 := eq.symm ▸ (bounds G z).1.ne'
  refine ⟨B.relIndex (C ⊓ L), Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := B.subgroupOf (C ⊓ L))), ?_, ?_⟩
  · rw [← eq]
    exact relIndex_le_of_le_right (H := B) inf_le_left ne
  · change B.relIndex L ∣ B.relIndex (C ⊓ L) * C.relIndex L
    rw [relIndex_inf_mul_relIndex]
    exact relIndex_dvd_of_le_left L inf_le_left

def allowed (m n : ℕ) : Prop := n = 1 ∨ n = m ∨ (m = 2 ∧ (n = 4 ∨ n = 8))

instance (m n : ℕ) : Decidable (allowed m n) := by unfold allowed; infer_instance

set_option maxHeartbeats 3000000 in
theorem arithmetic : ∀ m i j k : Fin 4, 0 < m.val → allowed m.val i.val →
    (j.val = 1 ∨ j.val = m.val ∨ (m.val < j.val ∧
      (m.val + j.val = 3 ∨ 2*m.val + j.val ≤ 3))) →
    0 < k.val → k.val ≤ m.val → j.val ∣ k.val*i.val → 0 < i.val → allowed m.val j.val := by
  decide +kernel

variable [IsPreprimitive G (Fin 4)]

theorem propagate {z : (Fin 4)} (hz : z ∈ rest) (hm : ∀ y ∈ rest, d G z ≤ d G y) (x : (Fin 4)) :
    allowed (d G z) (d G x) := by
  let H := stabilizer G (0 : (Fin 4))
  obtain ⟨a,ha⟩ := exists_smul_eq G (0 : (Fin 4)) z
  let S := (H : Set G) ∪ {a}
  have hfull : Subgroup.closure S = ⊤ := by
    apply (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : (Fin 4))).2
    refine lt_of_le_not_ge (fun g hg => Subgroup.subset_closure (Or.inl hg)) ?_
    intro h
    have h0 : a • (0 : (Fin 4)) = 0 := h (Subgroup.subset_closure (Or.inr rfl))
    exact mem_rest.mp hz (ha.symm.trans h0)
  have hfull' : Submonoid.closure S = ⊤ := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, hfull]
    rfl
  obtain ⟨g,rfl⟩ := exists_smul_eq G (0 : (Fin 4)) x
  refine Submonoid.induction_of_closure_eq_top_right
    (motive := fun f : G => allowed (d G z) (d G (f • (0 : (Fin 4))))) hfull' g ?_ ?_
  · rw [one_smul]
    exact Or.inl (relIndex_eq_one.mpr le_rfl)
  · intro f b hb ih
    rw [mul_smul]
    rcases hb with hb | hb
    · rw [show b • (0 : (Fin 4)) = 0 from hb]
      exact ih
    · have : b = a := hb
      rw [this,ha]
      obtain ⟨k,hk,hle,hd⟩ := pair G z f
      exact arithmetic ⟨_,(bounds G z).2⟩ ⟨_,(bounds G (f • (0 : (Fin 4)))).2⟩
        ⟨_,(bounds G (f • z)).2⟩ ⟨k,lt_of_le_of_lt hle (bounds G z).2⟩
        (bounds G z).1 ih (room G hz hm _) hk hle hd (bounds G _).1

theorem nonregular (h : ∀ x, d G x = 1) : False := by
  have hb : stabilizer G (0 : (Fin 4)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact Perm.ext fun x => (show stabilizer G (0 : (Fin 4)) ≤ stabilizer G x from
      relIndex_eq_one.mp (h x)) hg
  have hc := (stabilizer G (0 : (Fin 4))).card_mul_index
  rw [index_stabilizer_of_transitive, Nat.card_fin, hb, card_bot, one_mul] at hc
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [← hc]; decide)
  have hm := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G (0 : (Fin 4))
  rw [hb] at hm
  have hs : Nat.card (zpowers g) = 2 := (Nat.card_zpowers _).trans hg
  have ht : zpowers g = ⊤ := hm.2 _ (bot_lt_iff_ne_bot.mpr (by
    intro e
    rw [e,card_bot] at hs
    omega))
  rw [ht,card_top] at hs
  omega

theorem special : ∃ z ∈ rest, d G z = 3 := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image rest (d G) (Finset.card_pos.mp (by rw [rest_card]; decide))
  have hp := propagate G hz hm
  have h1 : d G z ≠ 1 := by
    intro h
    apply nonregular G
    intro x
    have hx := hp x
    unfold allowed at hx
    omega
  have hd : d G z ∣ rest.card := by
    apply divides G
    intro x hx
    refine ⟨inside G hx,?_⟩
    have h := hm x hx
    have h₀ := (bounds G z).1
    rcases hp x with e | e | ⟨e,f⟩
    · omega
    · rw [e]
    · rw [e]
      rcases f with f | f <;> rw [f] <;> decide
  rw [rest_card] at hd
  exact ⟨z,hz,((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left h1⟩

theorem stabilizer_special : 3 ∣ Nat.card (stabilizer G (0 : (Fin 4))) := by
  obtain ⟨z,_,hz⟩ := special G
  have h : d G z ∣ Nat.card (stabilizer G (0 : (Fin 4))) := relIndex_dvd_card _ _
  exact dvd_trans (dvd_of_eq hz.symm) h

end Small4

namespace Six
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def s : Sym 6 := table ![0,2,3,4,5,1] ![0,5,1,2,3,4] (by decide) (by decide)
def a : Sym 6 := table ![1,0,2,4,3,5] ![1,0,2,4,3,5] (by decide) (by decide)
def b : Sym 6 := table ![1,0,3,2,5,4] ![1,0,3,2,5,4] (by decide) (by decide)
def c : Sym 6 := table ![1,2,0,3,4,5] ![2,0,1,3,4,5] (by decide) (by decide)
def sw : Fin 24 → Sym 6 := ![
  table ![1,0,2,3,4,5] ![1,0,2,3,4,5] (by decide) (by decide),
  table ![1,0,2,3,5,4] ![1,0,2,3,5,4] (by decide) (by decide),
  table ![1,0,2,4,3,5] ![1,0,2,4,3,5] (by decide) (by decide),
  table ![1,0,2,4,5,3] ![1,0,2,5,3,4] (by decide) (by decide),
  table ![1,0,2,5,3,4] ![1,0,2,4,5,3] (by decide) (by decide),
  table ![1,0,2,5,4,3] ![1,0,2,5,4,3] (by decide) (by decide),
  table ![1,0,3,2,4,5] ![1,0,3,2,4,5] (by decide) (by decide),
  table ![1,0,3,2,5,4] ![1,0,3,2,5,4] (by decide) (by decide),
  table ![1,0,3,4,2,5] ![1,0,4,2,3,5] (by decide) (by decide),
  table ![1,0,3,4,5,2] ![1,0,5,2,3,4] (by decide) (by decide),
  table ![1,0,3,5,2,4] ![1,0,4,2,5,3] (by decide) (by decide),
  table ![1,0,3,5,4,2] ![1,0,5,2,4,3] (by decide) (by decide),
  table ![1,0,4,2,3,5] ![1,0,3,4,2,5] (by decide) (by decide),
  table ![1,0,4,2,5,3] ![1,0,3,5,2,4] (by decide) (by decide),
  table ![1,0,4,3,2,5] ![1,0,4,3,2,5] (by decide) (by decide),
  table ![1,0,4,3,5,2] ![1,0,5,3,2,4] (by decide) (by decide),
  table ![1,0,4,5,2,3] ![1,0,4,5,2,3] (by decide) (by decide),
  table ![1,0,4,5,3,2] ![1,0,5,4,2,3] (by decide) (by decide),
  table ![1,0,5,2,3,4] ![1,0,3,4,5,2] (by decide) (by decide),
  table ![1,0,5,2,4,3] ![1,0,3,5,4,2] (by decide) (by decide),
  table ![1,0,5,3,2,4] ![1,0,4,3,5,2] (by decide) (by decide),
  table ![1,0,5,3,4,2] ![1,0,5,3,4,2] (by decide) (by decide),
  table ![1,0,5,4,2,3] ![1,0,4,5,3,2] (by decide) (by decide),
  table ![1,0,5,4,3,2] ![1,0,5,4,3,2] (by decide) (by decide)]
def cert : Fin 24 → ℕ × ℕ × ℕ := ![(194,0,0),(5157,0,0),(0,3,552),(932,0,0),(890,0,0),(2600,0,0),(6801,0,0),(0,552,3),(662,0,0),(33,0,0),(242,0,0),(3854,0,0),(890,0,0),(206,0,0),(2372,0,0),(3854,0,0),(0,148,658),(455,0,0),(26,0,0),(26,0,0),(26,0,0),(0,580,162),(113,0,0),(26,0,0)]

def word (x : Sym 6) : ℕ → ℕ → Sym 6
  | 0,_ => 1
  | n+1,t => if t ≤ 1 then 1 else (if t%2 = 0 then s else x) * word x n (t/2)

lemma word_in {H : Groups 6} (hs : s ∈ H) {x : Sym 6} (hx : x ∈ H) (n t : ℕ) :
    word x n t ∈ H := by
  induction n generalizing t with
  | zero => exact H.one_mem
  | succ n ih =>
    rw [word]
    split
    · exact H.one_mem
    · exact H.mul_mem (by split <;> assumption) (ih _)

set_option maxHeartbeats 6000000 in
lemma inspect : ∀ i : Fin 24, word (sw i) 28 (cert i).1 = c ∨
    (word (sw i) 28 (cert i).2.1 = a ∧ word b 28 (cert i).2.2 = sw i) := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma exhaust : ∀ i j k l : Fin 6, 1 < i → 1 < j → 1 < k → 1 < l →
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ t : Fin 24, sw t 2 = i ∧ sw t 3 = j ∧ sw t 4 = k ∧ sw t 5 = l := by decide +kernel

lemma identify_swap (g : Sym 6) (h0 : g 0 = 1) (h1 : g 1 = 0) : ∃ t : Fin 24, g = sw t := by
  have hn (i : Fin 6) (h : 1 < i) : 1 < g i := by
    have hi : g i ≠ 0 := fun e => absurd (g.injective (e.trans h1.symm)) (by omega)
    have hj : g i ≠ 1 := fun e => absurd (g.injective (e.trans h0.symm)) (by omega)
    omega
  obtain ⟨t,h2,h3,h4,h5⟩ := exhaust _ _ _ _ (hn 2 (by decide)) (hn 3 (by decide))
    (hn 4 (by decide)) (hn 5 (by decide)) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide))
  have hh := (by decide : ∀ t, sw t 0 = 1 ∧ sw t 1 = 0) t
  refine ⟨t,Perm.ext fun i => ?_⟩
  fin_cases i
  · exact h0.trans hh.1.symm
  · exact h1.trans hh.2.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · exact h5.symm

lemma so : orderOf s = 5 := orderOf_eq_prime (by decide) (by decide)

lemma cycle {x : Sym 6} (ho : orderOf x = 5) : x.IsCycle :=
  Perm.isCycle_of_prime_order' (by rw [ho]; decide) (by rw [Fintype.card_fin,ho]; decide)

lemma move (i : Fin 6) (hi : i ≠ 0) (j : Fin 6) (hj : j ≠ 0) :
    ∃ u ∈ C s, u i = j := by
  have h : ∀ x : Fin 6, x ≠ 0 → s x ≠ x := by decide
  obtain ⟨k,he⟩ := (cycle so).exists_zpow_eq (h i hi) (h j hj)
  exact ⟨_,(C s).zpow_mem gen k,he⟩

lemma narrow {H : Groups 6} (ht : TransitiveSubgroup 6 H) (hs : s ∈ H) (hc : c ∉ H) :
    two s a ≤ H ∧ H ≤ two s b := by
  have he : C s ≤ H := zpowers_le.mpr hs
  have hf : C s ≤ two s b := le_sup_left
  have test (g : Sym 6) (hg : g ∈ H) (hm : g 0 ≠ 0) : a ∈ H ∧ g ∈ two s b := by
    have hi : g⁻¹ 0 ≠ 0 := by
      intro h
      exact hm (by simpa using (congrArg g h).symm)
    obtain ⟨p,hp,hp'⟩ := move _ hm 1 (by decide)
    obtain ⟨q,hq,hq'⟩ := move 1 (by decide) _ hi
    have h0 (t : Sym 6) (ht : t ∈ C s) : t 0 = 0 :=
      (show C s ≤ stabilizer (Sym 6) (0 : Fin 6) from zpowers_le.mpr (show s 0 = 0 by decide)) ht
    obtain ⟨i,hi⟩ := identify_swap (p*g*q)
      (by change p (g (q 0)) = _; rw [h0 _ hq,hp'])
      (by change p (g (q 1)) = _; rw [hq']; simpa using h0 _ hp)
    have hw : sw i ∈ H := hi ▸ H.mul_mem (H.mul_mem (he hp) hg) (he hq)
    rcases inspect i with h|⟨h,h'⟩
    · exact (hc (h ▸ word_in hs hw 28 (cert i).1)).elim
    have hsw : sw i ∈ two s b := h' ▸ word_in (H := two s b) first second 28 (cert i).2.2
    rw [← hi] at hsw
    exact ⟨h ▸ word_in hs hw 28 (cert i).2.1,by
      simpa [mul_assoc] using (two s b).mul_mem ((two s b).inv_mem (hf hp))
        ((two s b).mul_mem hsw ((two s b).inv_mem (hf hq)))⟩
  obtain ⟨u,hu,hu'⟩ := ht 0 1
  have h := test u hu (by rw [hu']; decide)
  refine ⟨two_le hs h.1,fun g hg => ?_⟩
  by_cases hm : g 0 = 0
  · have hv := test _ (H.mul_mem hu hg) (by rw [Perm.mul_apply,hm,hu']; decide)
    simpa using (two s b).mul_mem ((two s b).inv_mem h.2) hv.2
  · exact (test g hg hm).2

end Six
end Twelve

namespace Twelve

open Equiv Subgroup Prim MulAction OMA.S_oeis_a002106

lemma nothing_between {F : Type} [Group F] [Finite F] {A B C : Subgroup F}
    (ha : A ≤ B) (hb : B ≤ C) (h : Nat.card C = 2 * Nat.card A) : B = A ∨ B = C := by
  obtain ⟨n,hn⟩ := card_dvd_of_le ha
  have hd := card_dvd_of_le hb
  rw [hn,h,mul_comm 2] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hd)
    with h' | h'
  · exact Or.inl (eq_of_le_of_card_ge ha (by rw [hn,h',mul_one])).symm
  · exact Or.inr (eq_of_le_of_card_ge hb (by rw [hn,h',h,mul_comm]))

lemma at_least_alt {n : ℕ} [Nontrivial (Fin n)] {G : Groups n}
    (h : Alt n ≤ G) : G = Alt n ∨ G = ⊤ := by
  apply nothing_between h le_top
  rw [card_top]
  exact two_mul_nat_card_alternatingGroup.symm

lemma hit_three {n : ℕ} {G : Groups n} (hp : IsPreprimitive G (Fin n)) (hn : n < 6)
    (h : 3 ∣ Nat.card G) : Alt n ≤ G := by
  obtain ⟨x,hx,ho⟩ := prime_element h
  have hcy : x.IsCycle := Perm.isCycle_of_prime_order' (by rw [ho]; decide)
    (by rw [Fintype.card_fin,ho]; omega)
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp
    (card_support_eq_three_iff.mp (hcy.orderOf.symm.trans ho)) hx

lemma diag_pair {n : ℕ} [NeZero n] (h : n ∣ 12) (x y : Sym n) :
    (two x y).map (diag h) = span [enc (diag h x),enc (diag h y)] := by
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    exact two_le (gen_mem List.mem_cons_self) (gen_mem (List.mem_cons_of_mem _ List.mem_cons_self))
  · apply span_le
    intro g hg
    simp only [List.mem_cons,enc_inj.eq_iff,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact ⟨_,first,rfl⟩
    · exact ⟨_,second,rfl⟩

namespace Six
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev L := two s a
abbrev R := two s b

lemma Leven : L ≤ Alt 6 := two_le (Perm.mem_alternatingGroup.mpr (by decide))
  (Perm.mem_alternatingGroup.mpr (by decide))

lemma Rodd : b ∉ Alt 6 := by rw [Perm.mem_alternatingGroup]; decide

def zL : Chain := [⟨0,[0x7ba986154320,0xb9a867534201],0x1000000005,0x313505⟩,⟨1,[0x7ba986154320,0x789ab6123450],0x1110214,0x111⟩,⟨2,[0x89ab76234510],0x1,0x0⟩]
set_option maxHeartbeats 600000 in
lemma sizeL : Nat.card L = 60 := by
  let h : (6 : ℕ) ∣ 12 := by decide
  have he : (L.map (diag h)) = grp zL := by
    rw [L,diag_pair,grp]
    apply congrArg span
    decide +kernel +revert
  rw [← card_map_of_injective (K := L) (diag_inj h),he,(valid_sound (c := zL) (by decide +kernel)).card]
  rfl

def zR : Chain := [⟨0,[0x7ba986154320,0xab8967452301],0x1000000005,0x312505⟩,⟨1,[0x7ba986154320,0x97a8b6314250],0x1110004,0x14⟩,⟨2,[0xa8b976425310],0x3,0x0⟩]
set_option maxHeartbeats 600000 in
lemma sizeR : Nat.card R = 120 := by
  let h : (6 : ℕ) ∣ 12 := by decide
  have he : (R.map (diag h)) = grp zR := by
    rw [R,diag_pair,grp]
    apply congrArg span
    decide +kernel +revert
  rw [← card_map_of_injective (K := R) (diag_inj h),he,(valid_sound (c := zR) (by decide +kernel)).card]
  rfl

lemma Lsub : L ≤ R := by
  have ha : a ∈ R := by
    have he : word b 28 552 = a := by decide
    exact he ▸ word_in (H := R) first second 28 552
  exact two_le first ha

def Four (G : Groups 6) : Prop := G = L ∨ G = R ∨ G = Alt 6 ∨ G = ⊤

lemma classify (G : Groups 6) [IsPreprimitive G (Fin 6)] : ∃ u : Sym 6, Four (G.map (MulAut.conj u)) := by
  have hd := dvd_trans (Small6.stabilizer_special G) (stabilizer G (0 : Fin 6)).card_subgroup_dvd_card
  obtain ⟨x,hx,ho⟩ := prime_element hd
  have hc : IsConj x s := ((cycle ho).isConj_iff (cycle so)).mpr
    (by rw [← (cycle ho).orderOf,← (cycle so).orderOf,ho,so])
  obtain ⟨u,he⟩ := isConj_iff.mp hc
  let J : Groups 6 := G.map (MulAut.conj u)
  have hs : s ∈ J := ⟨x,hx,he⟩
  have ht : TransitiveSubgroup 6 J := by
    intro i j
    obtain ⟨i,rfl⟩ := u.surjective i
    obtain ⟨j,rfl⟩ := u.surjective j
    obtain ⟨g,hg⟩ := exists_smul_eq G i j
    change g.val i = j at hg
    exact ⟨_,⟨g.val,g.2,rfl⟩,by change u (g.val (u⁻¹ (u i))) = _; simp [hg]⟩
  refine ⟨u,?_⟩
  by_cases h : c ∈ J
  · have h' : u⁻¹ * c * u ∈ G := by
      obtain ⟨g,hg,he⟩ := h
      change u*g*u⁻¹ = c at he
      rw [← he]; simpa [mul_assoc] using hg
    have hc : (u⁻¹*c*u).support.card = 3 := by
      have he : (u⁻¹*c*(u⁻¹)⁻¹).support.card = c.support.card := Perm.card_support_conj
      rw [inv_inv,show c.support.card = 3 by decide] at he
      exact he
    have ha : Alt 6 ≤ G := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
      inferInstance (card_support_eq_three_iff.mp hc) h'
    have hj : Alt 6 ≤ J := by
      intro a ha'
      have : u⁻¹*a*u ∈ Alt 6 := by
        rw [Perm.mem_alternatingGroup]
        simp [Perm.mem_alternatingGroup.mp ha']
      exact ⟨_,ha this,by simp [MulAut.conj_apply,mul_assoc]⟩
    exact Or.inr (Or.inr (at_least_alt hj))
  · obtain ⟨hl,hr⟩ := narrow ht hs h
    rcases nothing_between hl hr (by rw [sizeR,sizeL]) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Six
end Twelve

namespace Twelve

open Prim Subgroup Equiv MulAction OMA.S_oeis_a002106 Pool

variable {n : ℕ} [NeZero n] {ts : List (List ℕ)}

def CoversSmall (n : ℕ) [NeZero n] (h : n ∣ 12) (ts : List (List ℕ)) :=
  ∀ G : Groups n, TransitiveSubgroup n G → Has (diag h).range (G.map (diag h)) ts

lemma install {h : n ∣ 12} (hc : CoversSmall n h ts) {z : Chain} (hd : grp z = (diag h).range) :
    Supplies (grp z) n ts := by
  rw [hd]
  intro Q hl ht
  let G := Q.comap (diag h)
  have he : G.map (diag h) = Q := diag_eq h hl
  exact he ▸ hc G (diag_trans h (by rwa [he]))

lemma conj_small (h : n ∣ 12) (G : Groups n) (v : Sym n)
    (hc : Has (diag h).range ((G.map (MulAut.conj v)).map (diag h)) ts) :
    Has (diag h).range (G.map (diag h)) ts :=
  Has.trans (D := (diag h).range) ⟨diag h v,⟨v,rfl⟩,diag_conj h G v⟩ hc

lemma dense_map (h : n ∣ 12) {G : Groups n} (ht : TransitiveSubgroup n G) :
    Dense n (G.map (diag h)) := by
  intro x y hx hy
  obtain ⟨g,hg,he⟩ := ht ⟨x.val,hx⟩ ⟨y.val,hy⟩
  refine ⟨diag h g,⟨g,hg,rfl⟩,Fin.ext ?_⟩
  have hf := diag_pt h g ⟨x.val,hx⟩
  rwa [he,show pt x.val = x from pt_val x] at hf

lemma dense_across {H : GP} (hd : Dense n H) {b : ℕ} (hb : b ≤ n) (hh : n ≤ 12) :
    Across b H := by
  intro i hi
  have h := lt_of_lt_of_le hi hb
  have he := val_pt (lt_of_lt_of_le h hh)
  obtain ⟨g,hg,he'⟩ := hd 0 (pt i) (NeZero.pos _) (by rwa [he])
  exact ⟨g,hg,by rw [he',he,Nat.mod_eq_of_lt hi]⟩

lemma move_trans {G : Groups n} (ht : TransitiveSubgroup n G) (u : Sym n) :
    TransitiveSubgroup n (G.map (MulAut.conj u)) := by
  intro x y
  obtain ⟨x,rfl⟩ := u.surjective x
  obtain ⟨y,rfl⟩ := u.surjective y
  obtain ⟨p,hp,rfl⟩ := ht x y
  exact ⟨_,⟨p,hp,rfl⟩,by change u (p (u⁻¹ (u x))) = _; simp⟩

lemma smallBlock {k b : ℕ} [NeZero k] [NeZero b] (h : k*b ∣ 12)
    {G : Groups (k*b)} (ht : TransitiveSubgroup (k*b) G) {B : Set (Fin (k*b))}
    (hb : IsBlock G B) (hc : B.ncard = k) {z : Chain} (hv : valid z)
    (hz : ((gens z).all (blockTest (k*b) b) && size z == b.factorial * k.factorial ^ b) = true)
    (hs : ∀ H : GP, H ≤ grp z → Across b H → Clear (k*b) 2 H → Has (diag h).range H ts) :
    Has (diag h).range (G.map (diag h)) ts := by
  obtain ⟨u,hu⟩ := relabel (b := b) ht hb hc
  apply conj_small h G u
  have hd := dense_map h (move_trans ht u)
  have he : b ≤ k*b := Nat.le_mul_of_pos_left b (NeZero.pos k)
  refine hs _ ?_ (dense_across hd he (short_n h)) ⟨hd,fun _ _ _ hh => hh⟩
  rintro _ ⟨g,hg,rfl⟩
  exact wreath_exact h hv hz _ (hu g hg)

lemma small_step {a : Book} {p : Pool} {D : GP} {z t : Chain} {h : n ∣ 12}
    {bs : List ℕ} (hw : p.Layer D (grp z)) (hs : Supplies D p.b a.lower)
    (hp : a.checked p bs n 2) (hv : valid t) (he : grp t = (diag h).range)
    (hl : (gens z).all (sift t))
    (ht : checkList n 2 (sift t) ts false (a.raw p) a.tags)
    (H : GP) (hH : H ≤ grp z) (ha : Across p.b H) (hc : Clear n 2 H) :
    Has (diag h).range H ts := by
  rw [← he]
  exact stage hw hs hp (contains hv hl) (by rw [he]; exact diag_range h)
    (sift_guard hv) ht (by simp) H hH ha hc

lemma nearly_full (h : n ∣ 12) {z : Chain} (hv : valid z) (ht : gens z ∈ ts)
    (he : ((gens z).all (diagTest n) && size z == n.factorial) = true) :
    Has (diag h).range ((⊤ : Groups n).map (diag h)) ts := by
  refine ⟨_,ht,?_⟩
  change In _ _ (grp z)
  rw [diag_chain h hv he,← MonoidHom.range_eq_map]
  exact In.rfl _ _

lemma even_full [Nontrivial (Fin n)] (h : n ∣ 12) {z : Chain} (hv : valid z)
    (ht : gens z ∈ ts) (x y : Sym n)
    (he : span (gens z) = span [enc (diag h x),enc (diag h y)])
    (hc : size z = Nat.factorial n / 2)
    (hx : x ∈ Alt n) (hy : y ∈ Alt n) :
    Has (diag h).range ((Alt n).map (diag h)) ts := by
  have hp : (two x y).map (diag h) = grp z := by rw [diag_pair,grp,he]
  have hxy := eq_of_le_of_card_ge (two_le hx hy) (by
    rw [Alt,nat_card_alternatingGroup,Nat.card_fin,← hc,← (valid_sound hv).card,
      ← hp,card_map_of_injective (diag_inj h)])
  refine ⟨_,ht,?_⟩
  change In _ _ (grp z)
  rw [← hp,hxy]
  exact In.rfl _ _

end Twelve

namespace Twelve
open Equiv Prim MulAction Subgroup OMA.S_oeis_a002106 Pool

lemma span_double (g : ℕ) : span [g] = span [g,g] := by simp [span]

lemma trans_dvd {n : ℕ} [NeZero n] {G : Groups n} (ht : TransitiveSubgroup n G) :
    n ∣ Nat.card G := by
  have := pretrans ht
  have h := (stabilizer G (0 : Fin n)).index_dvd_card
  rwa [index_stabilizer_of_transitive,Nat.card_fin] at h

lemma full_two {G : Groups 2} (ht : TransitiveSubgroup 2 G) : G = ⊤ := by
  apply eq_of_le_of_card_ge le_top
  rw [card_top,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  change 2 ≤ Nat.card G
  exact Nat.le_of_dvd Nat.card_pos (trans_dvd ht)

lemma full_three {G : Groups 3} (ht : TransitiveSubgroup 3 G) : G = Alt 3 ∨ G = ⊤ := by
  have := pretrans ht
  exact at_least_alt (hit_three (IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; decide))
    (by decide) (trans_dvd ht))

lemma d2 : grp z12d4 = (diag (n:=2) (by decide)).range :=
  diag_chain _ validz12d4 (by decide +kernel)

lemma d3 : grp z13d6 = (diag (n:=3) (by decide)).range :=
  diag_chain _ validz13d6 (by decide +kernel)

lemma d4 : grp z14d4 = (diag (n:=4) (by decide)).range :=
  diag_chain _ validz14d4 (by decide +kernel)

lemma d6 : grp z16d6 = (diag (n:=6) (by decide)).range :=
  diag_chain _ validz16d6 (by decide +kernel)

def zzfull224 : Chain := [⟨0,[0xab8967452301],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full224 : Has (diag (n:=2) (by decide)).range ((⊤ : Groups 2).map (diag (n:=2) (by decide))) a224.lower := by
  exact nearly_full _ (z := zzfull224) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma start224 : CoversSmall 2 (by decide) a224.lower := by
  intro G ht
  rw [full_two ht]
  exact full224
def zzfull226 : Chain := [⟨0,[0xab8967452301],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full226 : Has (diag (n:=2) (by decide)).range ((⊤ : Groups 2).map (diag (n:=2) (by decide))) a226.lower := by
  exact nearly_full _ (z := zzfull226) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma start226 : CoversSmall 2 (by decide) a226.lower := by
  intro G ht
  rw [full_two ht]
  exact full226
def zzeven2312 : Chain := [⟨0,[0x9ba687354021],0x2,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma even2312 : Has (diag (n:=3) (by decide)).range ((Alt 3).map (diag (n:=3) (by decide))) a2312.lower := by
  refine even_full _ (z := zzeven2312) (by decide +kernel) (by decide +kernel)
    (table ![1,2,0] ![2,0,1] (by decide) (by decide)) (table ![1,2,0] ![2,0,1] (by decide) (by decide)) ?_ (by decide +kernel)
    (Perm.mem_alternatingGroup.mpr (by decide +kernel)) (Perm.mem_alternatingGroup.mpr (by decide +kernel))
  apply Eq.trans (span_double _); apply congrArg span
  decide +kernel

def zzfull2312 : Chain := [⟨0,[0x9ba687354021,0x9ab678345012],0x112,0x2⟩,⟨1,[0xab9786453120],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full2312 : Has (diag (n:=3) (by decide)).range ((⊤ : Groups 3).map (diag (n:=3) (by decide))) a2312.lower := by
  exact nearly_full _ (z := zzfull2312) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma start2312 : CoversSmall 3 (by decide) a2312.lower := by
  intro G ht
  rcases full_three ht with rfl|rfl
  · exact even2312
  · exact full2312

def zzeven236 : Chain := [⟨0,[0x9ba687354021],0x2,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma even236 : Has (diag (n:=3) (by decide)).range ((Alt 3).map (diag (n:=3) (by decide))) a236.lower := by
  refine even_full _ (z := zzeven236) (by decide +kernel) (by decide +kernel)
    (table ![1,2,0] ![2,0,1] (by decide) (by decide)) (table ![1,2,0] ![2,0,1] (by decide) (by decide)) ?_ (by decide +kernel)
    (Perm.mem_alternatingGroup.mpr (by decide +kernel)) (Perm.mem_alternatingGroup.mpr (by decide +kernel))
  apply Eq.trans (span_double _); apply congrArg span
  decide +kernel

def zzfull236 : Chain := [⟨0,[0xa9b768435102,0xb9a867534201],0x112,0x2⟩,⟨1,[0xab9786453120],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full236 : Has (diag (n:=3) (by decide)).range ((⊤ : Groups 3).map (diag (n:=3) (by decide))) a236.lower := by
  exact nearly_full _ (z := zzfull236) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma start236 : CoversSmall 3 (by decide) a236.lower := by
  intro G ht
  rcases full_three ht with rfl|rfl
  · exact even236
  · exact full236

def zzeven2412 : Chain := [⟨0,[0x9a8b56471203,0x8b9a47560312],0x11103,0x213⟩,⟨1,[0x9ba857641320],0x2,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma even2412 : Has (diag (n:=4) (by decide)).range ((Alt 4).map (diag (n:=4) (by decide))) a2412.lower := by
  refine even_full _ (z := zzeven2412) (by decide +kernel) (by decide +kernel)
    (table ![3,0,2,1] ![1,3,2,0] (by decide) (by decide)) (table ![2,1,3,0] ![3,1,0,2] (by decide) (by decide)) ?_ (by decide +kernel)
    (Perm.mem_alternatingGroup.mpr (by decide +kernel)) (Perm.mem_alternatingGroup.mpr (by decide +kernel))
  apply congrArg span
  decide +kernel

def zzfull2412 : Chain := [⟨0,[0xb98a75463102,0x9ab856741230],0x13,0x212313⟩,⟨1,[0x9ab856741230,0xab9867542310],0x12,0x0⟩,⟨2,[0xab9867542310],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full2412 : Has (diag (n:=4) (by decide)).range ((⊤ : Groups 4).map (diag (n:=4) (by decide))) a2412.lower := by
  exact nearly_full _ (z := zzfull2412) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def zzeven2612 : Chain := [⟨0,[0x7ba986154320,0xba9687543021],0x1000000005,0x413505⟩,⟨1,[0x7ba986154320,0xa97b86431520],0x11104,0x214413⟩,⟨2,[0x98ba76325410,0xb8a976524310],0x11003,0x10⟩,⟨3,[0xa9b876435210],0x2,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma even2612 : Has (diag (n:=6) (by decide)).range ((Alt 6).map (diag (n:=6) (by decide))) a2612.lower := by
  refine even_full _ (z := zzeven2612) (by decide +kernel) (by decide +kernel)
    (table ![0,2,3,4,5,1] ![0,5,1,2,3,4] (by decide) (by decide)) (table ![1,2,0,3,4,5] ![2,0,1,3,4,5] (by decide) (by decide)) ?_ (by decide +kernel)
    (Perm.mem_alternatingGroup.mpr (by decide +kernel)) (Perm.mem_alternatingGroup.mpr (by decide +kernel))
  apply congrArg span
  decide +kernel

def zzfull2612 : Chain := [⟨0,[0xba6897540231,0x879ab6213450],0x1101015,0x313515⟩,⟨1,[0x879ab6213450,0x89ba76235410],0x14,0x312414⟩,⟨2,[0x89ba76235410,0xb8a976524310],0x11003,0x112010⟩,⟨3,[0x9ba876354210,0x9ab876345210],0x112,0x2⟩,⟨4,[0xab9876453210],0x1,0x0⟩]
set_option maxHeartbeats 5000000 in
lemma full2612 : Has (diag (n:=6) (by decide)).range ((⊤ : Groups 6).map (diag (n:=6) (by decide))) a2612.lower := by
  exact nearly_full _ (z := zzfull2612) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma hitL : Has (diag (n:=6) (by decide)).range (Six.L.map (diag (by decide))) a2612.lower := by
  rw [Six.L,diag_pair,← d6]
  refine ⟨[0xb6a987504321,0x8a7b96241530],by decide +kernel,?_⟩
  exact match_sound (l := [0x7ba986154320,0xb9a867534201]) (t := [0xb6a987504321,0x8a7b96241530]) (c := 0x1001804210010144000450349876ba32105476ba98105432) (sift_guard validz16d6)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
lemma hitR : Has (diag (n:=6) (by decide)).range (Six.R.map (diag (by decide))) a2612.lower := by
  rw [Six.R,diag_pair,← d6]
  refine ⟨[0xab8967452301,0x7ba986154320],by decide +kernel,?_⟩
  exact match_sound (l := [0x7ba986154320,0xab8967452301]) (t := [0xab8967452301,0x7ba986154320]) (c := 0x44100441014ba9876543210ba9876543210) (sift_guard validz16d6)
    (by decide +kernel)

end Twelve

namespace Twelve
open Equiv Prim MulAction Subgroup OMA.S_oeis_a002106 Pool

set_option maxHeartbeats 2000000 in
lemma start2412 : CoversSmall 4 (by decide) a2412.lower := by
  intro G ht
  rcases split_blocks ht with hp | ⟨B,hb,hl,hu,hd,_⟩
  · have h := dvd_trans (Small4.stabilizer_special G) (stabilizer G (0 : Fin 4)).card_subgroup_dvd_card
    rcases at_least_alt (hit_three hp (by decide) h) with rfl|rfl
    · exact even2412
    · exact full2412
  · have he := (by decide : ∀ i : Fin 4, 1 < i.val → i.val ∣ 4 → i.val = 2) ⟨_,hu⟩ hl hd
    exact smallBlock (k := 2) (b := 2) _ ht hb he validz22d4 (by decide +kernel)
      (small_step layer224 (install start224 d2) check224 validz14d4 d4 (by decide +kernel) merge224)

set_option maxHeartbeats 3000000 in
lemma start2612 : CoversSmall 6 (by decide) a2612.lower := by
  intro G ht
  rcases split_blocks ht with hp | ⟨B,hb,hl,hu,hd,_⟩
  · obtain ⟨u,h⟩ := Six.classify G
    apply conj_small _ G u
    rcases h with h|h|h|h
    · rw [h]; exact hitL
    · rw [h]; exact hitR
    · rw [h]; exact even2612
    · rw [h]; exact full2612
  · rcases (by decide : ∀ i : Fin 6, 1 < i.val → i.val ∣ 6 → i.val = 2 ∨ i.val = 3)
        ⟨_,hu⟩ hl hd with he|he
    · exact smallBlock (k := 2) (b := 3) _ ht hb he validz23d6 (by decide +kernel)
        (small_step layer236 (install start236 d3) check236 validz16d6 d6 (by decide +kernel) merge236)
    · have hs := middle layer226 (install start226 d2) validz22d6 check226 merge226
      exact smallBlock (k := 3) (b := 2) _ ht hb he validz32d6 (by decide +kernel)
        (small_step layer326 hs check326 validz16d6 d6 (by decide +kernel) merge326)

def mainList := (a2612.reps p26d12 ++ a3412.reps p34d12 ++ a4312.reps p43d12).map span ++ Prim.reps

lemma main_len : mainList.length = 290 := by
  rw [mainList,List.length_append,List.length_map,List.length_append,List.length_append,
    num2612,num3412,num4312]
  rfl

variable {G : GP}

def Fold (G : GP) := ∃ K ∈ mainList, Related G K

lemma foldIn {ts : List (List ℕ)}
    (h : ts ⊆ a2612.reps p26d12 ++ a3412.reps p34d12 ++ a4312.reps p43d12)
    (ht : Has ⊤ G ts) : Fold G := by
  obtain ⟨l,hl,he⟩ := ht
  exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨l,h hl,rfl⟩),he.related⟩

lemma fold_move {H : GP} (hi : In ⊤ G H) (hf : Fold H) : Fold G := by
  obtain ⟨K,hk,he⟩ := hf
  exact ⟨_,hk,hi.related.trans he⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
lemma short_blocks (ht : TransitiveSubgroup 12 G) :
    Fold G ∨ ∃ B : Set X, IsBlock G B ∧ B.ncard = 6 ∧ MinSize G 6 := by
  rcases split_blocks ht with hp|⟨B,hb,hl,hu,hd,hm⟩
  · obtain ⟨K,hk,he⟩ := Prim.cover G ht
    exact Or.inl ⟨K,List.mem_append_right _ hk,he⟩
  rcases (by decide : ∀ i : Fin 12, 1 < i.val → i.val ∣ 12 →
    i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 6) ⟨_,hu⟩ hl hd with he|he|he|he
  · left
    change B.ncard = 2 at he
    rw [he] at hm
    obtain ⟨u,hu⟩ := relabel (k:=2) (b:=6) ht hb he
    have hi : In ⊤ G (G.map (MulAut.conj u)) := ⟨u,mem_top _,rfl⟩
    apply fold_move hi
    have hc := (clear_twelve ht hm).map entire hi
    have hl' : G.map (MulAut.conj u) ≤ grp z26d12 := by
      intro g hg
      have hh := wreath_exact (k:=2) (b:=6) (by decide) validz26d12 (by decide +kernel) g (hu g hg)
      rwa [diag_full] at hh
    exact foldIn (ts:=a2612.reps p26d12) (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (lastStage layer2612 (install start2612 d6)
        check2612 merge2612 _ hl' (dense_across hc.1 (by decide) le_rfl) hc)
  · left
    change B.ncard = 3 at he
    rw [he] at hm
    obtain ⟨u,hu⟩ := relabel (k:=3) (b:=4) ht hb he
    have hi : In ⊤ G (G.map (MulAut.conj u)) := ⟨u,mem_top _,rfl⟩
    apply fold_move hi
    have hc := (clear_twelve ht hm).map entire hi
    have hl' : G.map (MulAut.conj u) ≤ grp z34d12 := by
      intro g hg
      have hh := wreath_exact (k:=3) (b:=4) (by decide) validz34d12 (by decide +kernel) g (hu g hg)
      rwa [diag_full] at hh
    exact foldIn (ts:=a3412.reps p34d12) (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
      (lastStage layer3412 (middle (p:=p24d12) (a:=a2412) (b:=a3412) layer2412 (install start2412 d4) validz24d12 check2412 merge2412)
        check3412 merge3412 _ hl' (dense_across hc.1 (by decide) le_rfl) hc)
  · left
    change B.ncard = 4 at he
    rw [he] at hm
    obtain ⟨u,hu⟩ := relabel (k:=4) (b:=3) ht hb he
    have hi : In ⊤ G (G.map (MulAut.conj u)) := ⟨u,mem_top _,rfl⟩
    apply fold_move hi
    have hc := (clear_twelve ht hm).map entire hi
    have hl' : G.map (MulAut.conj u) ≤ grp z43d12 := by
      intro g hg
      have hh := wreath_exact (k:=4) (b:=3) (by decide) validz43d12 (by decide +kernel) g (hu g hg)
      rwa [diag_full] at hh
    exact foldIn (ts:=a4312.reps p43d12) (fun _ hx => List.mem_append_right _ hx)
      (lastStage layer4312 (middle (p:=p33d12) (a:=a3312) (b:=a4312) layer3312 (middle (p:=p23d12) (a:=a2312) (b:=a3312) layer2312 (install start2312 d3) validz23d12 check2312 merge2312) validz33d12 check3312 merge3312)
        check4312 merge4312 _ hl' (dense_across hc.1 (by decide) le_rfl) hc)
  · change B.ncard = 6 at he
    rw [he] at hm
    exact Or.inr ⟨B,hb,he,hm⟩

end Twelve

namespace Twelve.Halves
open Equiv Prim MulAction Subgroup OMA.S_oeis_a002106
open scoped Pointwise
abbrev I := Fin 6
abbrev S := Sym 6
abbrev J := Groups 6

def Acts (f : I → X) (g : P) (x : S) := ∀ i, g (f i) = f (x i)

namespace Acts
variable {f : I → X} {g h : P} {x y : S}

lemma one (f : I → X) : Acts f 1 1 := fun _ => rfl
lemma mul (hg : Acts f g x) (hh : Acts f h y) : Acts f (g*h) (x*y) := by
  intro i
  rw [Perm.mul_apply,hh,hg,Perm.mul_apply]
lemma inv (hg : Acts f g x) : Acts f g⁻¹ x⁻¹ := by
  intro i
  apply g.injective
  rw [hg]
  simp
lemma uniq (hg : Acts f g x) (hh : Acts f g y) (hi : Function.Injective f) : x = y :=
  Perm.ext fun i => hi ((hg i).symm.trans (hh i))
end Acts

variable {G : GP} {f : I → X} {g : P} {x : S}
def localG (G : GP) (f : I → X) : J where
  carrier := {x | ∃ g ∈ G, Acts f g x}
  one_mem' := ⟨1,G.one_mem,Acts.one f⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,u⟩ ⟨h,hh,v⟩
    exact ⟨_,G.mul_mem hg hh,u.mul v⟩
  inv_mem' := by
    rintro _ ⟨g,hg,u⟩
    exact ⟨_,G.inv_mem hg,u.inv⟩

lemma acts_of_overlap (hi : Function.Injective f) (hb : IsBlock G (Set.range f))
    (hg : g ∈ G) {i j : I} (he : g (f i) = f j) : ∃ x, Acts f g x := by
  have h : (⟨g,hg⟩ : G) • Set.range f = Set.range f :=
    hb.smul_eq_of_mem (Set.mem_range_self i) (show g (f i) ∈ Set.range f from ⟨j,he.symm⟩)
  have hh (k : I) : ∃ l, g (f k) = f l := by
    have hm : g (f k) ∈ Set.range f := h ▸ (show g (f k) ∈ (⟨g,hg⟩ : G) • Set.range f from
      ⟨f k,Set.mem_range_self _,rfl⟩)
    obtain ⟨l,hl⟩ := hm
    exact ⟨l,hl.symm⟩
  choose u hu using hh
  have h' : Function.Injective u := fun i j e =>
    hi (g.injective (by rw [hu,hu,e]))
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp h'),hu⟩

lemma local_primitive (hi : Function.Injective f) (hb : IsBlock G (Set.range f))
    (ht : TransitiveSubgroup 12 G) (hm : MinSize G 6) :
    IsPreprimitive (localG G f) I := by
  have htr : TransitiveSubgroup 6 (localG G f) := by
    intro i j
    obtain ⟨g,hg,he⟩ := ht (f i) (f j)
    obtain ⟨x,hx⟩ := acts_of_overlap hi hb hg he
    exact ⟨x,⟨g,hg,hx⟩,hi ((hx i).symm.trans he)⟩
  rcases split_blocks htr with h|⟨B,hB,hl,hu,_⟩
  · exact h
  have h : IsBlock G (f '' B) := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    rintro g _ ⟨i,hi',rfl⟩ ⟨j,hj,he⟩
    obtain ⟨x,hx⟩ := acts_of_overlap hi hb g.2 (show g.val (f i) = f j from he.symm)
    let q : localG G f := ⟨x,⟨_,g.2,hx⟩⟩
    have hq : q • B = B := hB.smul_eq_of_mem hi' (show x i ∈ B by
      rwa [show x i = j from hi ((hx i).symm.trans he.symm)])
    conv => rhs; rw [← hq]
    ext z
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨x k,⟨k,hk,rfl⟩,(hx k).symm⟩
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨_,⟨k,hk,rfl⟩,hx k⟩
  have hh := hm _ h
  rw [Set.ncard_image_of_injective _ hi] at hh
  exact (hu.not_ge (hh hl)).elim

lemma local_conj (G : GP) (f : I → X) (v : S) :
    localG G (f ∘ (v⁻¹ : S)) = (localG G f).map (MulAut.conj v) := by
  ext x
  constructor
  · rintro ⟨g,hg,hx⟩
    refine ⟨v⁻¹*x*v,⟨g,hg,?_⟩,by simp [MulAut.conj_apply,mul_assoc]⟩
    intro i
    simpa [Function.comp,Perm.mul_apply] using hx (v i)
  · rintro ⟨y,⟨g,hg,hy⟩,rfl⟩
    exact ⟨g,hg,fun i => by
      change g (f (v⁻¹ i)) = f (v⁻¹ (v (y (v⁻¹ i))))
      rw [hy]; simp⟩

structure Frame (G : GP) where
  l : I → X
  inj : Function.Injective l
  block : IsBlock G (Set.range l)
  four : Six.Four (localG G l)
  p : P
  mem : p ∈ G
  sep : ∀ i j, p (l i) ≠ l j

lemma frame_exists (ht : TransitiveSubgroup 12 G) {B : Set X} (hb : IsBlock G B)
    (hs : B.ncard = 6) (hm : MinSize G 6) : Nonempty (Frame G) := by
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card I = Nat.card B by
    rw [Nat.card_fin,Nat.card_coe_set_eq,hs])
  let a : I → X := fun i => e i
  have hi : Function.Injective a := Subtype.val_injective.comp e.injective
  have hr : Set.range a = B := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).2
    · intro h
      obtain ⟨i,he⟩ := e.surjective ⟨x,h⟩
      exact ⟨i,congrArg Subtype.val he⟩
  have hp := local_primitive hi (hr.symm ▸ hb) ht hm
  obtain ⟨v,hv⟩ := Six.classify (localG G a)
  let f : I → X := a ∘ (v⁻¹ : S)
  have hr' : Set.range f = B := (v⁻¹.surjective.range_comp a).trans hr
  have hne : B ≠ Set.univ := by intro h; rw [h,Set.ncard_univ,Nat.card_fin] at hs; contradiction
  obtain ⟨z,hz⟩ : ∃ z, z ∉ B := by by_contra! h; exact hne (Set.eq_univ_of_forall h)
  obtain ⟨p,hp,he⟩ := ht (f 0) z
  refine ⟨⟨f,hi.comp v⁻¹.injective,hr'.symm ▸ hb,by unfold f; rwa [local_conj],p,hp,?_⟩⟩
  intro i j h
  have hf (i) : f i ∈ B := hr' ▸ Set.mem_range_self i
  have hpb : (⟨p,hp⟩ : G) • B = B := hb.smul_eq_of_mem (hf i) (show p (f i) ∈ B by rw [h]; exact hf j)
  apply hz
  rw [← he,← hpb]
  exact ⟨_,hf _,rfl⟩

end Twelve.Halves

namespace Twelve.Halves.Frame
open Equiv Prim Subgroup OMA.S_oeis_a002106
variable {G : GP} (F : Frame G)

def r : I → X := fun i => F.p (F.l i)
lemma rinj : Function.Injective F.r := F.p.injective.comp F.inj

noncomputable def enum : I ⊕ I ≃ X := Equiv.ofBijective (Sum.elim F.l F.r) (by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Nat.card_sum,Nat.card_fin,Nat.card_fin]⟩
  intro u v h
  cases u <;> cases v
  · exact congrArg Sum.inl (F.inj h)
  · exact (F.sep _ _ h.symm).elim
  · exact (F.sep _ _ h).elim
  · exact congrArg Sum.inr (F.rinj h))

lemma split (z : X) : (∃ i, z = F.l i) ∨ ∃ i, z = F.r i := by
  obtain ⟨i,rfl⟩ := F.enum.surjective z
  cases i with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr i => exact Or.inr ⟨i,rfl⟩

abbrev H := localG G F.l

lemma has_turn : ∃ t : S, Acts F.l (F.p*F.p) t := by
  rcases F.split (F.p (F.p (F.l 0))) with ⟨i,h⟩|⟨i,h⟩
  · exact acts_of_overlap F.inj F.block (G.mul_mem F.mem F.mem) h
  · exact (F.sep _ _ (F.p.injective h)).elim

noncomputable def t := F.has_turn.choose
lemma turn : Acts F.l (F.p*F.p) F.t := F.has_turn.choose_spec
lemma turn_mem : F.t ∈ F.H := ⟨_,G.mul_mem F.mem F.mem,F.turn⟩

def K : Subgroup (S × S) where
  carrier := {z | ∃ g ∈ G, Acts F.l g z.1 ∧ Acts F.r g z.2}
  one_mem' := ⟨1,G.one_mem,Acts.one _,Acts.one _⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,u,v⟩ ⟨h,hh,w,z⟩
    exact ⟨_,G.mul_mem hg hh,u.mul w,v.mul z⟩
  inv_mem' := by
    rintro _ ⟨g,hg,u,v⟩
    exact ⟨_,G.inv_mem hg,u.inv,v.inv⟩

variable {F} {x y z : S} {g : P}

lemma complete (hg : g ∈ G) (hx : Acts F.l g x) : ∃ y, Acts F.r g y := by
  have hr : ∃ j, g (F.r 0) = F.r j := by
    rcases F.split (g (F.r 0)) with ⟨i,h⟩|h
    · exact (F.sep 0 (x⁻¹ i) (g.injective (by rw [hx]; simpa [r] using h))).elim
    · exact h
  obtain ⟨j,hj⟩ := hr
  obtain ⟨y,hy⟩ := acts_of_overlap F.inj F.block
    (G.mul_mem (G.mul_mem (G.inv_mem F.mem) hg) F.mem)
    (i:=0) (j:=j) (by change F.p⁻¹ (g (F.r 0)) = _; rw [hj]; simp [r])
  exact ⟨y,fun i => by simpa [r] using congrArg F.p (hy i)⟩

lemma lift (hx : x ∈ F.H) : ∃ y, (x,y) ∈ F.K := by
  obtain ⟨g,hg,ha⟩ := hx
  obtain ⟨y,hy⟩ := complete hg (F:=F) ha
  exact ⟨y,g,hg,ha,hy⟩

lemma left (h : (x,y) ∈ F.K) : x ∈ F.H := by
  obtain ⟨g,hg,hx,_⟩ := h
  exact ⟨g,hg,hx⟩

lemma rot (h : (x,y) ∈ F.K) : (y,F.t⁻¹*x*F.t) ∈ F.K := by
  obtain ⟨g,hg,hx,hy⟩ := h
  refine ⟨_,G.mul_mem (G.mul_mem (G.inv_mem F.mem) hg) F.mem,?_,?_⟩
  · intro i
    change F.p⁻¹ (g (F.r i)) = _
    rw [hy]; simp [r]
  · intro i
    apply F.p.injective
    have hh (j) : F.p (F.r j) = F.l (F.t j) := F.turn j
    change F.p (F.p⁻¹ (g (F.p (F.r i)))) = F.p (F.r _)
    rw [show F.p (F.p⁻¹ (g (F.p (F.r i)))) = g (F.p (F.r i)) by simp,hh,hx,hh]; simp

lemma right (h : (x,y) ∈ F.K) : y ∈ F.H := left (rot h)

lemma revrot (h : (x,y) ∈ F.K) : (F.t*y*F.t⁻¹,x) ∈ F.K := by
  have ht : (F.t,F.t) ∈ F.K :=
    ⟨_,G.mul_mem F.mem F.mem,F.turn,fun i => congrArg F.p (F.turn i)⟩
  have he : (F.t,F.t)*(y,F.t⁻¹*x*F.t)*(F.t,F.t)⁻¹ = (F.t*y*F.t⁻¹,x) := by
    ext <;> simp
  exact he ▸ F.K.mul_mem (F.K.mul_mem ht (rot h)) (F.K.inv_mem ht)

lemma liftR (hy : y ∈ F.H) : ∃ x, (x,y) ∈ F.K := by
  obtain ⟨z,hz⟩ := lift hy
  exact ⟨_,revrot hz⟩

lemma two_forms (F : Frame G) (hg : g ∈ G) :
    (∃ x, Acts F.l g x) ∨ ∃ x, Acts F.l (F.p⁻¹*g) x := by
  rcases F.split (g (F.l 0)) with ⟨i,h⟩|⟨i,h⟩
  · exact Or.inl (acts_of_overlap F.inj F.block hg h)
  · exact Or.inr (acts_of_overlap F.inj F.block (G.mul_mem (G.inv_mem F.mem) hg)
      (i:=0) (j:=i) (by rw [Perm.mul_apply,h]; simp [r]))

lemma realize (h : (x,y) ∈ F.K) (ha : Acts F.l g x) (hb : Acts F.r g y) : g ∈ G := by
  obtain ⟨u,hu,hu',hu''⟩ := h
  have he : g = u := by
    apply Perm.ext
    intro z
    rcases F.split z with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (ha i).trans (hu' i).symm
    · exact (hb i).trans (hu'' i).symm
  rwa [he]

end Twelve.Halves.Frame

namespace Twelve.Halves.Frame
open Equiv Subgroup Prim

variable {G D : GP} (F : Frame G) (E : Frame D) (v : S)

def Matches := ∀ x y, (x,y) ∈ F.K → (x,v*y*v⁻¹) ∈ E.K

def Fits := (v,E.t⁻¹*F.t*v⁻¹) ∈ E.K

def Embeds (G D : GP) := ∃ u : P, G.map (MulAut.conj u) ≤ D

lemma embed (hm : Matches F E v) (ht : Fits F E v) : Embeds G D := by
  let u : P := F.enum.symm.trans ((Equiv.sumCongr (Equiv.refl _) v).trans E.enum)
  have ul (i) : u (F.l i) = E.l i := by
    change u (F.enum (Sum.inl i)) = _
    simp [u]; rfl
  have ur (i) : u (F.r i) = E.r (v i) := by
    change u (F.enum (Sum.inr i)) = _
    simp [u]; rfl
  have ut (i) : u⁻¹ (E.l i) = F.l i := u.symm_apply_eq.mpr (ul i).symm
  have ub (i) : u⁻¹ (E.r i) = F.r (v⁻¹ i) := u.symm_apply_eq.mpr (by rw [ur]; simp)
  have fixed {g : P} (hg : g ∈ G) {x : S} (hx : Acts F.l g x) : MulAut.conj u g ∈ D := by
    obtain ⟨y,hy⟩ := complete (F:=F) hg hx
    apply realize (hm x y ⟨g,hg,hx,hy⟩)
    · intro i
      change u (g (u⁻¹ (E.l i))) = _
      rw [ut,hx,ul]
    · intro i
      change u (g (u⁻¹ (E.r i))) = _
      rw [ub,hy,ur]
      rfl
  have moved : MulAut.conj u F.p ∈ D := by
    suffices he : E.p⁻¹ * MulAut.conj u F.p ∈ D by
      simpa using D.mul_mem E.mem he
    apply realize (F:=E) ht
    · intro i
      change E.p⁻¹ (u (F.p (u⁻¹ (E.l i)))) = _
      rw [ut]
      change E.p⁻¹ (u (F.r i)) = _
      rw [ur]; simp [r]
    · intro i
      apply E.p.injective
      have h (j) : F.p (F.r j) = F.l (F.t j) := F.turn j
      have e (j) : E.p (E.r j) = E.l (E.t j) := E.turn j
      change E.p (E.p⁻¹ (u (F.p (u⁻¹ (E.r i))))) = E.p (E.r _)
      rw [ub,h,ul,e]; simp
  refine ⟨u,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  rcases F.two_forms hg with ⟨x,hx⟩|⟨x,hx⟩
  · exact fixed hg hx
  · have hh := fixed (G.mul_mem (G.inv_mem F.mem) hg) hx
    simpa [← map_mul] using D.mul_mem moved hh

lemma paired {G D : GP} (h : Embeds G D) (k : Embeds D G) : Related G D := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨_,eq_of_le_of_card_ge hu ?_⟩
  have hl := mono_size hv
  rw [card_map_of_injective (MulAut.conj v).injective] at hl
  rw [card_map_of_injective (MulAut.conj u).injective]
  exact hl
end Twelve.Halves.Frame

namespace Twelve.Six
open Equiv Prim Subgroup

def d : Sym 6 := table ![1,0,2,3,5,4] ![1,0,2,3,5,4] (by decide) (by decide)
def e : Sym 6 := table ![1,0,2,3,4,5] ![1,0,2,3,4,5] (by decide) (by decide)

lemma card_pair (x : Sym 6) (n : ℕ) (z : Chain)
    (hv : valid z) (hc : size z = n)
    (hh : [enc (diag (n:=6) (by decide) s),enc (diag (n:=6) (by decide) x)] = gens z) :
    Nat.card (two s x) = n := by
  rw [← card_map_of_injective (K := two s x) (diag_inj (n:=6) (by decide)),diag_pair,hh]
  exact (valid_sound hv).card.trans hc

def zd : Chain := [⟨0,[0x7ba986154320,0xab9867453201],0x1000000005,0x313505⟩,⟨1,[0x7ba986154320,0x97b8a6315240],0x1110104,0x102313⟩,⟨2,[0x98ba76325410,0xb8a976524310],0x11003,0x10⟩,⟨3,[0xa9b876435210],0x2,0x0⟩]
set_option maxHeartbeats 3000000 in
lemma sized : Nat.card (two s d) = 360 :=
  card_pair d _ zd (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup
def ze : Chain := [⟨0,[0x7ba986154320,0xba9867543201],0x1000000005,0x313505⟩,⟨1,[0x7ba986154320,0x7a98b6143250],0x1110004,0x204313⟩,⟨2,[0xab9876453210,0x8ba976254310],0x101003,0x202303⟩,⟨3,[0xab9876453210,0xb9a876534210],0x1002,0x10⟩,⟨4,[0xab9876453210],0x1,0x0⟩]
set_option maxHeartbeats 3000000 in
lemma sizee : Nat.card (two s e) = 720 :=
  card_pair e _ ze (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma d_alt : two s d = Alt 6 := by
  have hd : d ∈ Alt 6 := Perm.mem_alternatingGroup.mpr (by decide +kernel)
  apply eq_of_le_of_card_ge (two_le (Leven (show s ∈ L from first)) hd)
  rw [Alt,nat_card_alternatingGroup,Nat.card_fin,sized]
  decide

lemma e_top : two s e = ⊤ := by
  apply eq_of_le_of_card_ge le_top
  rw [card_top,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin,sizee]
  decide

end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup
def seed : Fin 4 → Sym 6 := ![a,b,d,e]
def core : Fin 4 → Sym 6 := ![a,a,d,d]
def other : Fin 4 → Sym 6 := ![a,b,sw 6,sw 23]
def home (i : Fin 4) := two s (seed i)


lemma home0 : home 0 = L := congrArg (two s) (show seed 0 = a from rfl)
lemma home1 : home 1 = R := congrArg (two s) (show seed 1 = b from rfl)
lemma home2 : home 2 = Alt 6 := (congrArg (two s) (show seed 2 = d from rfl)).trans d_alt
lemma home3 : home 3 = ⊤ := (congrArg (two s) (show seed 3 = e from rfl)).trans e_top

lemma index_home {H : Groups 6} (h : Four H) : ∃ i : Fin 4, H = home i := by
  rcases h with h|h|h|h
  · exact ⟨0,h.trans home0.symm⟩
  · exact ⟨1,h.trans home1.symm⟩
  · exact ⟨2,h.trans home2.symm⟩
  · exact ⟨3,h.trans home3.symm⟩

lemma core_mem (i : Fin 4) : core i ∈ home i := by
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  · rw [home0,show core 0 = a from rfl]
    exact second
  · rw [home1,show core 1 = a from rfl]
    exact Lsub second
  · rw [home2,show core 2 = d from rfl,← d_alt]
    exact second
  · rw [home3]
    exact mem_top _

end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup
lemma even_core (i : Fin 4) {x : Sym 6} (hx : x ∈ home i) (he : x ∈ Alt 6) :
    x ∈ two s (core i) := by
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  · rw [show core 0 = a from rfl]
    rw [home0] at hx
    exact hx
  · have hh : L ≤ R ⊓ Alt 6 := le_inf Lsub Leven
    rcases nothing_between hh inf_le_left (by rw [sizeR,sizeL]) with h|h
    · rw [show core 1 = a from rfl]
      rw [home1] at hx
      change x ∈ L
      rw [← h]
      exact ⟨hx,he⟩
    · exact (Rodd ((show R ≤ Alt 6 from h ▸ (inf_le_right : R ⊓ Alt 6 ≤ Alt 6)) second)).elim
  · rw [show core 2 = d from rfl,d_alt]; exact he
  · rw [show core 3 = d from rfl]
    rwa [d_alt]

lemma home_even {i : Fin 4} (h : i = 0 ∨ i = 2) : home i ≤ Alt 6 := by
  rcases h with rfl|rfl
  · rw [home0]; exact Leven
  · rw [home2]

lemma slot (i : Fin 4) : seed i * seed i = 1 ∧ seed i 0 = 1 := by
  exact (by decide +kernel : ∀ j : Fin 4, seed j * seed j = 1 ∧ seed j 0 = 1) i


end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup
def orbitWord (x : Sym 6) : List ℕ → Sym 6
  | [] => 1
  | j :: js => (s^j*x*(s^j)⁻¹) * orbitWord x js

def words : Fin 24 → List ℕ := ![[0,0,3,3,1,1],[0,3,2,0],[0,3,1],[0,0,2,2],[0,0,2,4,1,1],[0,2],[0,3,2,0],[0,2],[0,0,2,4,1,1],[0,1,4,2,3,1],[0,3,1],[0,0,2,2],[0,0,2,2],[0,3,1],[0,2],[0,0,0,4,2,0],[0,3,1],[0,3,2,0],[0,1,4,2,3,1],[0,0,0,4,2,0],[0,0,2,2],[0,0,0,4,0],[0,3,2,0],[0,0,3,3,1,1]]

set_option maxHeartbeats 5000000 in
lemma force : ∀ i : Fin 24, orbitWord (sw i * s * (sw i)⁻¹ * s⁻¹) (words i) = s :=
  by decide +kernel


end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup MulAction
lemma normal_seed {i : Fin 4} {N : Groups 6} (hn : ∀ g ∈ home i, ∀ x ∈ N, g*x*g⁻¹ ∈ N)
    (hx : ∃ x ∈ N, x ≠ 1) : two s (core i) ≤ N := by
  have hs : s ∈ home i := first
  have hC : C s ≤ home i := zpowers_le.mpr hs
  have hfix (u : Sym 6) (hu : u ∈ C s) : u 0 = 0 :=
    (show C s ≤ stabilizer (Sym 6) (0 : Fin 6) from zpowers_le.mpr (show s 0 = 0 by decide)) hu
  have hm (j : Fin 6) : ∃ g ∈ home i, g 0 = j := by
    by_cases h : j = 0
    · exact ⟨1,one_mem _,h.symm⟩
    obtain ⟨u,hu,he⟩ := move 1 (by decide) j h
    exact ⟨_,(home i).mul_mem (hC hu) (show seed i ∈ home i from second),by
      rw [Perm.mul_apply,(slot i).2,he]⟩
  obtain ⟨x,hx,hne⟩ := hx
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ j := by
    by_contra! hh
    exact hne (Perm.ext hh)
  obtain ⟨g,hg,he⟩ := hm j
  let y := g⁻¹*x*g
  have hy : y ∈ N := by simpa [y] using hn _ ((home i).inv_mem hg) _ hx
  have hy0 : y 0 ≠ 0 := by
    intro h
    apply hj
    simpa [y,he] using congrArg g h
  obtain ⟨u,hu,hu'⟩ := move _ hy0 1 (by decide)
  let z := u*y*u⁻¹
  have hz := hn _ (hC hu) _ hy
  have hz0 : z 0 = 1 := by
    change u (y (u⁻¹ 0)) = 1
    rw [hfix _ ((C s).inv_mem hu),hu']
  have hi : z⁻¹ 0 ≠ 0 := by
    intro h
    have hh := congrArg z h
    simp only [show z (z⁻¹ 0) = 0 by simp,hz0] at hh
    contradiction
  obtain ⟨v,hv,hv'⟩ := move 1 (by decide) _ hi
  obtain ⟨l,hl⟩ := identify_swap (z*v)
    (by rw [Perm.mul_apply,hfix _ hv,hz0]) (by rw [Perm.mul_apply,hv']; simp)
  have hh : sw l * s * (sw l)⁻¹ * s⁻¹ ∈ N := by
    have hc : v*s = s*v := by
      obtain ⟨m,rfl⟩ := hv
      exact ((Commute.refl s).zpow_left m).eq
    rw [← hl,mul_inv_rev,mul_assoc z v s,hc]
    convert N.mul_mem hz (hn s hs _ (N.inv_mem hz)) using 1
    change z*(s*v)*(v⁻¹*z⁻¹)*s⁻¹ = z*(s*z⁻¹*s⁻¹)
    group
  have hh' (w : List ℕ) : orbitWord (sw l * s * (sw l)⁻¹ * s⁻¹) w ∈ N := by
    induction w with
    | nil => exact N.one_mem
    | cons j w ih => exact N.mul_mem (hn (s^j) ((home i).pow_mem hs _) _ hh) ih
  have hs' : s ∈ N := force l ▸ hh' (words l)
  have hc : word (core i*s*(core i)⁻¹) 10 42 = core i :=
    (by decide +kernel : ∀ j : Fin 4, word (core j*s*(core j)⁻¹) 10 42 = core j) i
  exact two_le hs' (hc ▸ word_in hs' (hn _ (core_mem i) _ hs') 10 42)


end Twelve.Six

namespace Twelve.Six
open Equiv Prim Subgroup
def power : Sym 6 → ℕ → Sym 6
  | _,0 => 1
  | g,n+1 => g * power g n

def ord1 : Fin 4 → ℕ := ![5,4,5,6]
def ord2 : Fin 4 → ℕ := ![3,6,4,6]
def test (i : Fin 4) (y : Sym 6) : Prop :=
  y*y = 1 ∧ power (y*s) (ord1 i) = 1 ∧ power (y*s*s) (ord2 i) = 1

lemma checks : ∀ i : Fin 4, test i (seed i) := by unfold test; decide +kernel

set_option maxHeartbeats 6000000 in
lemma possible : ∀ i : Fin 4, ∀ j : Fin 24, test i (sw j) →
    sw j = seed i ∨ (2 ≤ i.val ∧ sw j = other i) := by
  unfold test
  decide +kernel


end Twelve.Six

namespace Twelve.Halves.Frame
open Equiv Prim Subgroup
variable {G D : GP} {F : Frame G} {E : Frame D} {i : Fin 4} {x y : S}

def kerL (F : Frame G) := F.K.comap (MonoidHom.inl S S)
lemma ker_def : x ∈ F.kerL ↔ (x,1) ∈ F.K := Iff.rfl
lemma kerR : x ∈ F.kerL ↔ (1,x) ∈ F.K := by
  constructor
  · intro h
    simpa using revrot (ker_def.mp h)
  · intro h
    exact ker_def.mpr (by simpa using rot h)

def Faith (F : Frame G) := ∀ x ∈ F.kerL, x = 1

lemma norm (F : Frame G) : ∀ g ∈ F.H, ∀ x ∈ F.kerL, g*x*g⁻¹ ∈ F.kerL := by
  intro g hg x hx
  obtain ⟨y,hy⟩ := lift hg
  apply ker_def.mpr
  have hh := F.K.mul_mem (F.K.mul_mem hy (ker_def.mp hx)) (F.K.inv_mem hy)
  simpa using hh

lemma sign_diff (h : Perm.sign x = Perm.sign y) : x*y⁻¹ ∈ Alt 6 := by
  rw [Perm.mem_alternatingGroup,map_mul,map_inv,h,mul_inv_cancel]

lemma odd_same (hx : x ∉ Alt 6) (hy : y ∉ Alt 6) : Perm.sign x = Perm.sign y := by
  rw [Perm.mem_alternatingGroup] at hx hy
  exact ((Int.units_eq_one_or _).resolve_left hx).trans ((Int.units_eq_one_or _).resolve_left hy).symm

def Full (F : Frame G) := ∀ x ∈ F.H, ∀ y ∈ F.H, (x,y) ∈ F.K
def Even (F : Frame G) :=
  ∀ x ∈ F.H, ∀ y ∈ F.H, (x,y) ∈ F.K ↔ Perm.sign x = Perm.sign y

lemma full_of (h : F.H ≤ F.kerL) : F.Full := by
  intro x hx y hy
  simpa using F.K.mul_mem (ker_def.mp (h hx)) (kerR.mp (h hy))

lemma wide (hi : F.H = Six.home i) (hn : ¬ F.Faith) :
    F.Full ∨ ((i = 1 ∨ i = 3) ∧ F.Even) := by
  have h : ∀ x ∈ F.H, x ∈ Alt 6 → x ∈ F.kerL := by
    have hx : ∃ x ∈ F.kerL, x ≠ 1 := by by_contra! h; exact hn h
    have hp := Six.normal_seed (i:=i) (N:=F.kerL) (by rw [← hi]; exact F.norm) hx
    exact fun x hx he => hp (Six.even_core i (hi ▸ hx) he)
  by_cases hall : F.H ≤ F.kerL
  · exact Or.inl (full_of hall)
  have hk : F.kerL ≤ Alt 6 := by
    intro x hx
    by_contra he
    apply hall
    intro y hy
    by_cases he' : y ∈ Alt 6
    · exact h _ hy he'
    have hx' := left (ker_def.mp hx)
    have hd := h _ (F.H.mul_mem hy (F.H.inv_mem hx')) (sign_diff (odd_same he' he))
    simpa using F.kerL.mul_mem hd hx
  have ho : i = 1 ∨ i = 3 := by
    by_contra hi'
    have hj : i = 0 ∨ i = 2 := by omega
    exact hall (fun x hx => h x hx (Six.home_even hj (hi ▸ hx)))
  have matching {x y : S} (he : (x,y) ∈ F.K) : Perm.sign x = Perm.sign y := by
    by_cases hx : x ∈ Alt 6
    · have hh : y ∈ F.kerL := kerR.mpr (by
        simpa using F.K.mul_mem (F.K.inv_mem (ker_def.mp (h _ (left he) hx))) he)
      rw [Perm.mem_alternatingGroup.mp hx,Perm.mem_alternatingGroup.mp (hk hh)]
    have hy : y ∉ Alt 6 := by
      intro hy
      apply hx
      apply hk
      apply ker_def.mpr
      simpa using F.K.mul_mem he (F.K.inv_mem (kerR.mp (h _ (right he) hy)))
    exact odd_same hx hy
  refine Or.inr ⟨ho,fun x hx y hy => ⟨matching,fun he => ?_⟩⟩
  obtain ⟨z,hz⟩ := lift hx
  have hh := h _ (F.H.mul_mem hy (F.H.inv_mem (right hz))) (sign_diff (he.symm.trans (matching hz)))
  simpa using F.K.mul_mem (kerR.mp hh) hz

lemma full_embed (hi : F.H = E.H) (he : E.Full) : Embeds G D := by
  apply embed F E 1
  · intro x y h
    simp only [one_mul,inv_one,mul_one]
    exact he x (hi ▸ left h) y (hi ▸ right h)
  · unfold Fits
    simp only [inv_one,mul_one]
    exact he _ E.H.one_mem _ (E.H.mul_mem (E.H.inv_mem E.turn_mem) (hi ▸ F.turn_mem))

lemma even_embed (hi : F.H = E.H) (hf : F.Even) (he : E.Even)
    (hs : Perm.sign F.t = Perm.sign E.t) : Embeds G D := by
  apply embed F E 1
  · intro x y h
    simp only [one_mul,inv_one,mul_one]
    exact (he x (hi ▸ left h) y (hi ▸ right h)).mpr ((hf x (left h) y (right h)).mp h)
  · unfold Fits
    simp only [inv_one,mul_one]
    apply (he _ E.H.one_mem _ (E.H.mul_mem (E.H.inv_mem E.turn_mem) (hi ▸ F.turn_mem))).mpr
    simp [hs]

end Twelve.Halves.Frame

namespace Twelve.Halves.Frame
open Equiv Prim Subgroup
variable {G D : GP} {F : Frame G} {E : Frame D} {i : Fin 4} {x y z v : S}

lemma uniqueL (hf : F.Faith) (h : (x,y) ∈ F.K) (k : (z,y) ∈ F.K) : x = z := by
  apply mul_inv_eq_one.mp
  apply hf
  apply ker_def.mpr
  simpa using F.K.mul_mem h (F.K.inv_mem k)

lemma uniqueR (hf : F.Faith) (h : (x,y) ∈ F.K) (k : (x,z) ∈ F.K) : y = z := by
  apply mul_inv_eq_one.mp
  apply hf
  apply kerR.mpr
  simpa using F.K.mul_mem h (F.K.inv_mem k)

lemma by_gens (hi : F.H = Six.home i) (hf : F.Faith)
    (T : Subgroup (S × S)) (hs : (Six.s,y) ∈ F.K) (hx : (Six.seed i,z) ∈ F.K)
    (h : (Six.s,y) ∈ T) (k : (Six.seed i,z) ∈ T) : F.K ≤ T := by
  let M := (F.K ⊓ T).map (MonoidHom.fst S S)
  have hl : F.H ≤ M := by
    rw [hi]
    exact two_le ⟨_,⟨hs,h⟩,rfl⟩ ⟨_,⟨hx,k⟩,rfl⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨u,w⟩,⟨hu,hw⟩,he⟩ := hl (left hab)
  change u = a at he
  subst u
  have e := uniqueR hf hab hu
  subst b
  exact hw

def relabelR (v : S) : S × S →* S × S where
  toFun p := (p.1,v*p.2*v⁻¹)
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

def Aligned (F : Frame G) (i : Fin 4) (w x : S) :=
  (Six.s,w⁻¹*Six.s*w) ∈ F.K ∧ (Six.seed i,w⁻¹*x*w) ∈ F.K

lemma agrees (hi : F.H = Six.home i) (hf : F.Faith) {u w : S}
    (hu : F.Aligned i u x) (hw : E.Aligned i w x) : Matches F E (w⁻¹*u) := by
  have h : F.K ≤ E.K.comap (relabelR (w⁻¹*u)) := by
    apply by_gens hi hf _ hu.1 hu.2
    · change (Six.s,w⁻¹*u*(u⁻¹*Six.s*u)*(w⁻¹*u)⁻¹) ∈ E.K
      simpa [mul_assoc] using hw.1
    · change (Six.seed i,w⁻¹*u*(u⁻¹*x*u)*(w⁻¹*u)⁻¹) ∈ E.K
      simpa [mul_assoc] using hw.2
  exact fun a b hab => h hab

lemma moves (hi : F.H = Six.home i) (a : I) : ∃ g ∈ F.H, g 0 = a := by
  rw [hi]
  by_cases ha : a = 0
  · exact ⟨1,one_mem _,ha.symm⟩
  obtain ⟨u,hu,he⟩ := Six.move 1 (by decide) a ha
  exact ⟨u * Six.seed i,mul_mem_sup hu gen,by rw [Perm.mul_apply,(Six.slot i).2,he]⟩

lemma central (hi : F.H = Six.home i) (h : ∀ x ∈ F.H, v*x = x*v) : v = 1 := by
  have hs : v*Six.s = Six.s*v := h _ (by rw [hi]; exact first)
  have h0 := congrArg (fun g : S => g 0) hs
  change v 0 = Six.s (v 0) at h0
  have he := (by decide : ∀ i : I, i = Six.s i → i = 0) _ h0
  apply Perm.ext
  intro a
  obtain ⟨u,hu,rfl⟩ := moves hi a
  exact (congrArg (fun g : S => g 0) (h _ hu)).trans (congrArg u he)

lemma fits_graph (hi : F.H = Six.home i) (he : E.Faith) (hv : v ∈ E.H)
    (hm : Matches F E v) : Fits F E v := by
  obtain ⟨w,hw⟩ := lift hv
  have hc : ∀ x ∈ F.H, (F.t⁻¹*E.t*w*v)*x = x*(F.t⁻¹*E.t*w*v) := by
    intro x hx
    obtain ⟨y,hy⟩ := liftR hx
    have h1 := hm _ _ (revrot hy)
    have ha := E.K.mul_mem (E.K.mul_mem hw (hm _ _ hy)) (E.K.inv_mem hw)
    change (v*y*v⁻¹,w*(v*x*v⁻¹)*w⁻¹) ∈ E.K at ha
    have hb := revrot ha
    have hh := uniqueL he hb h1
    change E.t*(w*(v*x*v⁻¹)*w⁻¹)*E.t⁻¹ = F.t*x*F.t⁻¹ at hh
    calc
      F.t⁻¹*E.t*w*v*x = F.t⁻¹*(E.t*(w*(v*x*v⁻¹)*w⁻¹)*E.t⁻¹)*E.t*w*v := by group
      _ = x*(F.t⁻¹*E.t*w*v) := by rw [hh]; group
  have hv' := central hi hc
  have hh : E.t⁻¹*F.t*v⁻¹ = w := by
    calc
      E.t⁻¹*F.t*v⁻¹ = E.t⁻¹*F.t*(F.t⁻¹*E.t*w*v)*v⁻¹ := by rw [hv',mul_one]
      _ = w := by group
  unfold Fits
  rwa [hh]
end Twelve.Halves.Frame

namespace Twelve.Halves.Frame

open Equiv Prim Subgroup MulAction
variable {G : GP} {F : Frame G} {i : Fin 4} {u v x y z w : S}

def Link (F : Frame G) (w x y : S) := (x,w⁻¹*y*w) ∈ F.K

lemma link_mul (h : F.Link w x y) (k : F.Link w u v) : F.Link w (x*u) (y*v) := by
  unfold Link at *
  simpa [mul_assoc] using F.K.mul_mem h k

lemma link_power (h : F.Link w x y) (n : ℕ) :
    F.Link w (Six.power x n) (Six.power y n) := by
  induction n with
  | zero => simp [Link,Six.power]; exact F.K.one_mem
  | succ n ih => exact link_mul h ih

lemma link_one (hf : F.Faith) (h : F.Link w x y) (he : x = 1) : y = 1 := by
  subst x
  have hh : w⁻¹*y*w = 1 := uniqueR hf h F.K.one_mem
  simpa [mul_assoc] using congrArg (fun a => w*a*w⁻¹) hh

lemma test_pass (hf : F.Faith) (hs : F.Link w Six.s Six.s)
    (hy : F.Link w (Six.seed i) y) : Six.test i y :=
  ⟨link_one hf (link_mul hy hy) (Six.checks i).1,
   link_one hf (link_power (link_mul hy hs) _) (Six.checks i).2.1,
   link_one hf (link_power (link_mul (link_mul hy hs) hs) _) (Six.checks i).2.2⟩

lemma s_align (hi : F.H = Six.home i) (hf : F.Faith) :
    ∃ w, F.Link w Six.s Six.s := by
  obtain ⟨y,hy⟩ := lift (F:=F) (x:=Six.s) (by rw [hi]; exact first)
  have h5 : y^5 = 1 := by
    have h := F.K.pow_mem hy 5
    have he : Six.s^5 = 1 := Six.so ▸ pow_orderOf_eq_one Six.s
    change (Six.s^5,y^5) ∈ F.K at h
    rw [he] at h
    exact uniqueR hf h F.K.one_mem
  have ho : orderOf y = 5 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one h5) with h|h
    · have he := orderOf_eq_one_iff.mp h
      subst y
      exact absurd (uniqueL hf hy F.K.one_mem) (by decide)
    · exact h
  have hc : IsConj y Six.s := ((Six.cycle ho).isConj_iff (Six.cycle Six.so)).mpr
    (by rw [← (Six.cycle ho).orderOf,← (Six.cycle Six.so).orderOf,ho,Six.so])
  obtain ⟨w,hw⟩ := isConj_iff.mp hc
  change w*y*w⁻¹ = Six.s at hw
  refine ⟨w,?_⟩
  have he : w⁻¹*Six.s*w = y := by rw [← hw]; simp [mul_assoc]
  unfold Link; rwa [he]

lemma align (hi : F.H = Six.home i) (hf : F.Faith) :
    ∃ w, F.Aligned i w (Six.seed i) ∨
      (2 ≤ i.val ∧ F.Aligned i w (Six.other i)) := by
  obtain ⟨u,hs⟩ := s_align hi hf
  obtain ⟨y,hy⟩ := lift (F:=F) (x:=Six.seed i) (by rw [hi]; exact second)
  have h0 : u (y (u⁻¹ 0)) ≠ 0 := by
    intro hh
    let T := (stabilizer S (u⁻¹ 0)).comap (MonoidHom.snd S S)
    have ht : F.K ≤ T := by
      apply by_gens hi hf _ hs hy
      · change u⁻¹ (Six.s (u (u⁻¹ 0))) = u⁻¹ 0
        simp [show Six.s 0 = 0 by decide]
      · change y (u⁻¹ 0) = u⁻¹ 0
        simpa using congrArg (u⁻¹ : S) hh
    have h (x : S) (hx : x ∈ F.H) : x (u⁻¹ 0) = u⁻¹ 0 := by
      obtain ⟨z,hz⟩ := liftR hx
      exact ht hz
    have e := (by decide : ∀ j : I, Six.s j = j → j = 0) _
      (h Six.s (by rw [hi]; exact first))
    have he := h (Six.seed i) (by rw [hi]; exact second)
    rw [e,(Six.slot i).2] at he
    contradiction
  obtain ⟨v,hv,he⟩ := Six.move _ h0 1 (by decide)
  let w := v*u
  let z := w*y*w⁻¹
  have hfix : v⁻¹ 0 = 0 :=
    (show C Six.s ≤ stabilizer S (0 : I) from zpowers_le.mpr (show Six.s 0 = 0 by decide))
      ((C Six.s).inv_mem hv)
  have hc : v⁻¹*Six.s = Six.s*v⁻¹ := by
    obtain ⟨k,hk⟩ := (C Six.s).inv_mem hv
    rw [← hk]
    exact ((Commute.refl Six.s).zpow_left k).eq
  have hs' : F.Link w Six.s Six.s := by
    have h : w⁻¹*Six.s*w = u⁻¹*Six.s*u := by
      simp only [w,mul_inv_rev,← mul_assoc]; rw [mul_assoc u⁻¹ v⁻¹,hc]; group
    unfold Link; rw [h]; exact hs
  have hz : F.Link w (Six.seed i) z := by
    unfold Link
    simpa [z,mul_assoc] using hy
  have ht := test_pass hf hs' hz
  have hz0 : z 0 = 1 := by
    change v (u (y ((v*u)⁻¹ 0))) = 1
    rw [mul_inv_rev,Perm.mul_apply,hfix,he]
  have hz1 : z 1 = 0 := by rw [← hz0,← Perm.mul_apply,ht.1]; rfl
  obtain ⟨j,hj⟩ := Six.identify_swap z hz0 hz1
  have hp := Six.possible i j (hj ▸ ht)
  rw [← hj] at hp
  refine ⟨w,?_⟩
  rcases hp with h|⟨h,k⟩
  · exact Or.inl ⟨hs',h ▸ hz⟩
  · exact Or.inr ⟨h,hs',k ▸ hz⟩

end Twelve.Halves.Frame

namespace Twelve.Halves.Frame
open Equiv Prim Subgroup MulAction
open scoped Pointwise
variable {G : GP} {F : Frame G} {i : Fin 4} {v : S}

lemma synchronized (hi : F.H = Six.home i) (hf : F.Faith) (ha : F.Aligned i v (Six.seed i))
    {x y : S} (h : (x,y) ∈ F.K) : y = v⁻¹*x*v := by
  let T : Subgroup (S × S) := {
    carrier := {p | p.2 = v⁻¹*p.1*v}
    one_mem' := by simp
    mul_mem' := by
      rintro ⟨x,y⟩ ⟨z,w⟩ hx hz
      change y = v⁻¹*x*v at hx
      change w = v⁻¹*z*v at hz
      simp [hx,hz,mul_assoc]
    inv_mem' := by
      rintro ⟨x,y⟩ hx
      change y = v⁻¹*x*v at hx
      simp [hx,mul_assoc] }
  have hl := by_gens hi hf T ha.1 ha.2 rfl rfl
  exact hl h

lemma small_pair (hi : F.H = Six.home i) (hf : F.Faith) (ha : F.Aligned i v (Six.seed i))
    (hm : MinSize G 6) : False := by
  have ht : F.t*v⁻¹ = v := by
    have hh : v⁻¹*F.t*v⁻¹ = 1 := by
      apply central hi
      intro x hx
      obtain ⟨y,hy⟩ := lift hx
      have h := synchronized hi hf ha (revrot hy)
      rw [synchronized hi hf ha hy] at h
      calc
        v⁻¹*F.t*v⁻¹*x = v⁻¹*(F.t*(v⁻¹*x*v)*F.t⁻¹)*v*(v⁻¹*F.t*v⁻¹) := by group
        _ = x*(v⁻¹*F.t*v⁻¹) := by rw [← h]
    simpa [mul_assoc] using congrArg (fun u => v*u) hh
  let B : I → Set X := fun j => {F.l j,F.r (v⁻¹ j)}
  have fix {g : P} (hg : g ∈ G) {x : S} (hx : Acts F.l g x) (j : I) :
      (⟨g,hg⟩ : G) • B j = B (x j) := by
    obtain ⟨y,hy⟩ := complete (F:=F) hg hx
    have he := synchronized hi hf ha (x:=x) (y:=y) ⟨g,hg,hx,hy⟩
    unfold B
    rw [Set.smul_set_insert,Set.smul_set_singleton]
    change {g (F.l j),g (F.r (v⁻¹ j))} = _
    rw [hx,hy,he]
    simp
  have mv (j : I) : (⟨F.p,F.mem⟩ : G) • B j = B (v j) := by
    have hh : F.p (F.r (v⁻¹ j)) = F.l (v j) :=
      (F.turn _).trans (congrArg F.l (congrArg (fun u : S => u j) ht))
    unfold B
    rw [Set.smul_set_insert,Set.smul_set_singleton]
    change {F.r j,F.p (F.r (v⁻¹ j))} = _
    rw [hh]
    simp [Set.pair_comm]
  have act (g : G) : ∃ j, g • B 0 = B j := by
    rcases F.two_forms g.2 with ⟨x,hx⟩|⟨x,hx⟩
    · exact ⟨_,fix g.2 hx 0⟩
    · have hh := fix (G.mul_mem (G.inv_mem F.mem) g.2) hx 0
      refine ⟨v (x 0),?_⟩
      rw [← mv,← hh,← mul_smul]
      congr 2
      exact Subtype.ext (show g.val = F.p*(F.p⁻¹*g.val) by simp)
  have hB : IsBlock G (B 0) := by
    apply isBlock_iff_smul_eq_or_disjoint.mpr
    intro g
    obtain ⟨j,hj⟩ := act g
    rw [hj]
    by_cases h : j = 0
    · exact Or.inl (by rw [h])
    right
    have h1 := F.inj.ne h
    have h2 := F.rinj.ne ((v⁻¹ : S).injective.ne h)
    have h3 : F.l j ≠ F.r (v⁻¹ 0) := (F.sep _ _).symm
    have h4 : F.r (v⁻¹ j) ≠ F.l 0 := F.sep _ _
    simp [B,h1,Set.disjoint_left]
    exact ⟨h3,h4,h2⟩
  have he : (B 0).ncard = 2 := Set.ncard_pair (F.sep _ _).symm
  have hh := hm _ hB
  rw [he] at hh
  exact absurd (hh (by decide)) (by decide)
end Twelve.Halves.Frame

namespace Twelve.Halves
open Equiv Prim Subgroup Twelve.Halves.Frame OMA.S_oeis_a002106

/-! ## Joining the two blocks

Four direct products, four groups with a parity constraint and three
extensions of graphs of automorphisms suffice. In the graph case the
inner action would give a system of pairs, treated earlier. -/

abbrev Tag := Fin 4 ⊕ ((Bool × Bool) ⊕ (Bool ⊕ Unit))

def bit (x : S) : Bool := decide (Perm.sign x = 1)

lemma same_bit {x y : S} (h : bit x = bit y) : Perm.sign x = Perm.sign y := by
  by_cases hx : Perm.sign x = 1
  · simp [bit,hx] at h
    exact hx.trans h.symm
  · simp [bit,hx] at h
    exact odd_same (fun he => hx (Perm.mem_alternatingGroup.mp he))
      (fun he => h (Perm.mem_alternatingGroup.mp he))

def code : Tag → GP → Prop
  | .inl i,G => ∃ F : Frame G, F.H = Six.home i ∧ F.Full
  | .inr (.inl (b,c)),G => ∃ F : Frame G, F.H = Six.home (if b then 1 else 3) ∧
      F.Even ∧ bit F.t = c
  | .inr (.inr (.inl c)),G => ∃ (F : Frame G) (v : S), F.H = Six.home 2 ∧ F.Faith ∧
      F.Aligned 2 v (Six.other 2) ∧ bit v = c
  | .inr (.inr (.inr _)),G => ∃ (F : Frame G) (v : S), F.H = Six.home 3 ∧ F.Faith ∧
      F.Aligned 3 v (Six.other 3)

variable {G D : GP}

lemma classify (F : Frame G) (hm : MinSize G 6) : ∃ t, code t G := by
  obtain ⟨i,hi⟩ := Six.index_home F.four
  by_cases hf : F.Faith
  · obtain ⟨v,ha|⟨h,ha⟩⟩ := align hi hf
    · exact (small_pair hi hf ha hm).elim
    rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
    · exact ⟨.inr (.inr (.inl (bit v))),F,v,hi,hf,ha,rfl⟩
    · exact ⟨.inr (.inr (.inr ())),F,v,hi,hf,ha⟩
  · rcases wide hi hf with h|⟨h,he⟩
    · exact ⟨.inl i,F,hi,h⟩
    rcases h with rfl|rfl
    · exact ⟨.inr (.inl (true,bit F.t)),F,hi,he,rfl⟩
    · exact ⟨.inr (.inl (false,bit F.t)),F,hi,he,rfl⟩

lemma compare {t : Tag} (h : code t G) (k : code t D) : Embeds G D := by
  rcases t with i|⟨b,c⟩|c|u
  · obtain ⟨F,hf,_⟩ := h
    obtain ⟨E,he,hE⟩ := k
    exact full_embed (hf.trans he.symm) hE
  · obtain ⟨F,hf,hF,hs⟩ := h
    obtain ⟨E,he,hE,ht⟩ := k
    exact even_embed (hf.trans he.symm) hF hE (same_bit (hs.trans ht.symm))
  · obtain ⟨F,v,hf,hF,ha,hs⟩ := h
    obtain ⟨E,w,he,hE,hb,ht⟩ := k
    have hm := agrees hf hF ha hb
    have hv : w⁻¹*v ∈ E.H := by
      rw [he,Six.home2,Perm.mem_alternatingGroup,map_mul,map_inv,same_bit (hs.trans ht.symm),
        inv_mul_cancel]
    exact embed F E _ hm (fits_graph hf hE hv hm)
  · obtain ⟨F,v,hf,hF,ha⟩ := h
    obtain ⟨E,w,he,hE,hb⟩ := k
    have hm := agrees hf hF ha hb
    have hv : w⁻¹*v ∈ E.H := by rw [he,Six.home3]; exact mem_top _
    exact embed F E _ hm (fits_graph hf hE hv hm)

lemma bound : ∃ s : List GP, s.length = 11 ∧
    ∀ G : GP, TransitiveSubgroup 12 G → ∀ B : Set X, MulAction.IsBlock G B →
      B.ncard = 6 → MinSize G 6 → ∃ H ∈ s, Related G H := by
  classical
  have hh (t : Tag) : ∃ H : GP, ∀ G, code t G → Related G H := by
    by_cases h : ∃ G, code t G
    · obtain ⟨H,hH⟩ := h
      exact ⟨H,fun G hG => paired (compare hG hH) (compare hH hG)⟩
    exact ⟨⊤,fun G hG => (h ⟨G,hG⟩).elim⟩
  choose f hf using hh
  refine ⟨(Finset.univ : Finset Tag).toList.map f,?_,?_⟩
  · rw [List.length_map,Finset.length_toList,Finset.card_univ]
    simp [Tag]
  intro G ht B hb hs hm
  obtain ⟨F⟩ := frame_exists ht hb hs hm
  obtain ⟨t,h⟩ := classify F hm
  exact ⟨f t,List.mem_map.mpr ⟨t,by simp,rfl⟩,hf _ _ h⟩

end Twelve.Halves

namespace Twelve
open Equiv Subgroup OMA.S_oeis_a002106

lemma upper : a 12 ≤ 301 := by
  classical
  obtain ⟨l,hl,hc⟩ := Halves.bound
  let all := mainList ++ l
  have hs : all.length = 301 := by rw [List.length_append,main_len,hl]
  have full (G : GP) (ht : TransitiveSubgroup 12 G) : ∃ K ∈ all, Related G K := by
    rcases short_blocks ht with ⟨K,hk,h⟩|⟨B,hb,hk,hm⟩
    · exact ⟨K,List.mem_append_left _ hk,h⟩
    obtain ⟨K,he,h⟩ := hc G ht B hb hk hm
    exact ⟨K,List.mem_append_right _ he,h⟩
  have ht : TransitiveSubgroup 12 ⊤ := fun x y => ⟨Equiv.swap x y,mem_top _,Equiv.swap_apply_left _ _⟩
  let chooseG (G : GP) : T 12 := if h : TransitiveSubgroup 12 G then ⟨G,h⟩ else ⟨⊤,ht⟩
  let cls (G : GP) := Quotient.mk (conjSetoid 12) (chooseG G)
  have he : (Finset.univ : Finset (Quotient (conjSetoid 12))) ⊆ (all.map cls).toFinset := by
    intro q _
    refine @Quotient.ind _ (conjSetoid 12) _ (fun z => ?_) q
    obtain ⟨K,hk,u,hu⟩ := full z.val z.2
    have hK : TransitiveSubgroup 12 K := hu ▸ trans_map z.2 u
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨K,hk,Eq.symm ?_⟩)
    apply Quotient.sound
    change conjRel 12 z (chooseG K)
    have ht' : chooseG K = ⟨K,hK⟩ := dif_pos hK
    rw [ht']
    exact ⟨u,hu⟩
  calc
    a 12 = (Finset.univ : Finset (Quotient (conjSetoid 12))).card := Finset.card_univ.symm
    _ ≤ (all.map cls).toFinset.card := Finset.card_le_card he
    _ ≤ (all.map cls).length := List.toFinset_card_le _
    _ = 301 := by rw [List.length_map,hs]

end Twelve

theorem OMA.solution : OMA.R_oeis_a002106_R1.H4 := by
  exact le_antisymm Twelve.upper Twelve.lower
