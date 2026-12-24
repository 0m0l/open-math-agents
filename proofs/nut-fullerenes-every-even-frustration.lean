import OMAStatements.S_nut_fullerenes_every_even_frustration
import Mathlib

open OMA.S_nut_fullerenes_every_even_frustration
open Finset

namespace NutStrip

section Maps

variable {V F : Type} {G : CubicMap V}
  {L : V × ℕ → F} {R : V × ℕ → V × ℕ}

lemma dm {d : V × ℕ} : d ∈ darts G ↔ d.1 ∈ G.vertices ∧ d.2 < 3 := by
  simp only [darts, mem_product, mem_range]

structure MapOk (G : CubicMap V) (L : V × ℕ → F) (R : V × ℕ → V × ℕ) : Prop where
  simple : IsSimpleCubic G
  mem : ∀ d ∈ darts G, R d ∈ darts G
  inv : ∀ d ∈ darts G, R (R d) = d
  src : ∀ d ∈ darts G, (R d).1 = dest G d
  along : ∀ d ∈ darts G, L (turn (R d)) = L d
  diff : ∀ d ∈ darts G, L (turn d) ≠ L d
  unique : ∀ d ∈ darts G, ∀ e ∈ darts G, L d = L e → L (R d) = L (R e) → d = e

lemma MapOk.tgt (H : MapOk G L R) (d : V × ℕ) (hd : d ∈ darts G) :
    dest G (R d) = d.1 := by
  rw [← H.src _ (H.mem _ hd), H.inv _ hd]

lemma MapOk.right (H : MapOk G L R) (d : V × ℕ) (hd : d ∈ darts G) :
    L (R d) = L (turn d) := by
  have h := H.along _ (H.mem _ hd)
  rw [H.inv _ hd] at h
  exact h.symm

lemma dart_unique (H : IsSimpleCubic G) {d e : V × ℕ} (hd : d ∈ darts G) (he : e ∈ darts G)
    (h : d.1 = e.1) (k : dest G d = dest G e) : d = e := by
  refine Prod.ext h ((H _ he).2.2.1 _ (dm.mp hd).2 ?_)
  unfold dest at k
  rw [h] at k
  exact k

def back (d : V × ℕ) : V × ℕ := (d.1, (d.2 + 2) % 3)

lemma turn_mem (d : V × ℕ) (hd : d ∈ darts G) : turn d ∈ darts G :=
  dm.mpr ⟨(dm.mp hd).1, Nat.mod_lt _ (by decide)⟩

lemma back_mem (d : V × ℕ) (hd : d ∈ darts G) : back d ∈ darts G :=
  dm.mpr ⟨(dm.mp hd).1, Nat.mod_lt _ (by decide)⟩

lemma back_turn (d : V × ℕ) (hd : d.2 < 3) : back (turn d) = d := by
  refine Prod.ext rfl ?_
  simp only [back, turn]
  omega

lemma turn_back (d : V × ℕ) (hd : d.2 < 3) : turn (back d) = d := by
  refine Prod.ext rfl ?_
  simp only [back, turn]
  omega

abbrev Bit := ZMod 2

def bit (c : Bool) : Bit := if c then 1 else 0

lemma twice (u : Bit) : u + u = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

def cross (c : V → Bool) (G : CubicMap V) (d : V × ℕ) : Bit :=
  if c d.1 = c (dest G d) then 0 else 1

lemma parity (H : MapOk G L R) (c : V → Bool) (m : F → Bit) :
    ∑ d ∈ darts G, m (L d) * cross c G d = 0 := by
  have he : (∑ d ∈ darts G, m (L d) * bit (c (dest G d))) =
      ∑ d ∈ darts G, m (L d) * bit (c d.1) := by
    refine sum_nbij' (fun d => turn (R d)) (fun d => R (back d))
      (fun d hd => turn_mem _ (H.mem d hd)) (fun d hd => H.mem _ (back_mem d hd)) ?_ ?_ ?_
    · intro d hd
      rw [back_turn _ (dm.mp (H.mem _ hd)).2, H.inv _ hd]
    · intro d hd
      rw [H.inv _ (back_mem _ hd), turn_back _ (dm.mp hd).2]
    · intro d hd
      rw [H.along d hd]
      change _ = m (L d) * bit (c (R d).1)
      rw [H.src d hd]
  have hx (d : V × ℕ) : cross c G d = bit (c d.1) + bit (c (dest G d)) := by
    unfold cross
    cases c d.1 <;> cases c (dest G d) <;> decide
  simp_rw [hx, mul_add]
  rw [sum_add_distrib, he, twice]

lemma mate (H : MapOk G L R) (c : V → Bool) {d : V × ℕ} (hd : d ∈ darts G)
    (hc : c d.1 ≠ c (dest G d)) :
    ∃ e ∈ darts G, L e = L d ∧ c e.1 ≠ c (dest G e) ∧ e ≠ d := by
  classical
  by_contra hn
  have h := parity H c (fun f => if f = L d then 1 else 0)
  rw [sum_eq_single_of_mem d hd] at h
  · simp [cross, hc] at h
  · intro e he hne
    by_cases hL : L e = L d
    · have ha : c e.1 = c (dest G e) :=
        Classical.byContradiction fun hce => hn ⟨e, he, hL, hce, hne⟩
      simp [cross, ha]
    · simp [hL]

lemma odd_boundary (H : MapOk G L R) (c : V → Bool) (m : F → Bit)
    (hodd : ∑ d ∈ darts G, m (L d) = 1) :
    ∃ d ∈ darts G, c d.1 = c (dest G d) ∧ m (L d) ≠ m (L (R d)) := by
  by_contra hn
  have hzero : ∑ d ∈ darts G, (m (L d) - m (L d) * cross c G d) = 0 := by
    refine sum_involution (fun d _ => R d) ?_ ?_ H.mem H.inv
    · intro d hd
      unfold cross
      rw [H.src _ hd, H.tgt _ hd]
      by_cases he : c d.1 = c (dest G d)
      · have hm : m (L d) = m (L (R d)) :=
          Classical.byContradiction fun h => hn ⟨d, hd, he, h⟩
        rw [if_pos he, if_pos he.symm, hm, twice]
      · simp [he, Ne.symm he]
    · intro d hd _ eq
      have t := H.src d hd
      rw [eq] at t
      exact (H.simple _ hd).2.1 t.symm
  rw [sum_sub_distrib, hodd, parity H c m, sub_zero] at hzero
  exact one_ne_zero hzero

lemma count_labels (G : CubicMap V) (L : V × ℕ → F) (P : Finset F)
    (p5 : ∀ f ∈ P, (faceDarts G L f).card = 5)
    (p6 : ∀ f ∉ P, (faceDarts G L f).card = 0 ∨ (faceDarts G L f).card = 6)
    (m : F → Bit) : ∑ d ∈ darts G, m (L d) = ∑ f ∈ P, m f := by
  classical
  let S := (darts G).image L ∪ P
  have hS : ∀ d ∈ darts G, L d ∈ S := fun d hd => mem_union_left _ (mem_image_of_mem L hd)
  rw [← sum_fiberwise_of_maps_to hS (fun d => m (L d))]
  have eq (f : F) : (∑ d ∈ (darts G).filter (fun d => L d = f), m (L d)) =
      (faceDarts G L f).card • m f := by
    change (∑ d ∈ faceDarts G L f, m (L d)) = _
    rw [← sum_const]
    refine sum_congr rfl fun d hd => ?_
    have hf : L d = f := (mem_filter.mp hd).2
    rw [hf]
  simp_rw [eq]
  have hp : P ⊆ S := fun _ hf => mem_union_right _ hf
  calc
    _ = ∑ f ∈ P, (faceDarts G L f).card • m f := by
      symm
      refine sum_subset hp ?_
      intro f _ h
      rcases p6 f h with h0 | h6
      · rw [h0, zero_smul]
      · rw [h6, nsmul_eq_mul, show ((6 : ℕ) : Bit) = 0 by decide, zero_mul]
    _ = _ := by
      refine sum_congr rfl fun f hf => ?_
      rw [p5 _ hf, nsmul_eq_mul, show ((5 : ℕ) : Bit) = 1 by decide, one_mul]

lemma euler (G : CubicMap V) (L : V × ℕ → F) (P : Finset F) (hP : P.card = 12)
    (p5 : ∀ f ∈ P, (faceDarts G L f).card = 5)
    (p6 : ∀ f ∉ P, (faceDarts G L f).card = 0 ∨ (faceDarts G L f).card = 6) :
    2 * G.vertices.card + 2 * (usedFaces G L).card = (darts G).card + 4 := by
  classical
  let U := (darts G).image L
  have hsub : P ⊆ U := by
    intro f hf
    have hp : 0 < (faceDarts G L f).card := by rw [p5 _ hf]; decide
    obtain ⟨d,hd⟩ := card_pos.mp hp
    simp only [faceDarts, mem_filter] at hd
    exact mem_image.mpr ⟨d,hd.1,hd.2⟩
  have tot : (∑ f ∈ U, (faceDarts G L f).card) = (darts G).card :=
    (card_eq_sum_card_image L (darts G)).symm
  have extras : (∑ f ∈ U, if f ∈ P then 1 else 0) = (12 : ℕ) := by
    calc
      _ = ∑ f ∈ P, if f ∈ P then 1 else 0 :=
        by
          symm
          refine sum_subset hsub ?_
          intro f _ hf
          exact if_neg hf
      _ = ∑ _f ∈ P, (1 : ℕ) := sum_congr rfl fun f hf => if_pos hf
      _ = 12 := (card_eq_sum_ones P).symm.trans hP
  have six : (∑ f ∈ U, ((faceDarts G L f).card + if f ∈ P then 1 else 0)) = U.card * 6 := by
    apply sum_const_nat
    intro f hf
    by_cases h : f ∈ P
    · rw [if_pos h, p5 _ h] <;> decide
    rw [if_neg h, add_zero]
    rcases p6 f h with z | z
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
      have hpos : 0 < (faceDarts G L (L d)).card :=
        card_pos.mpr ⟨d, by simpa [faceDarts] using hd⟩
      omega
    · exact z
  rw [sum_add_distrib, tot, extras] at six
  have deg : (darts G).card = G.vertices.card * 3 := by
    rw [darts, card_product, card_range]
  change 2 * G.vertices.card + 2 * U.card = (darts G).card + 4
  omega

lemma pack (H : MapOk G L R) {k : ℕ} (m : Fin k → F → Bit)
    (hodd : ∀ i, ∑ d ∈ darts G, m i (L d) = 1)
    (hsep : ∀ d ∈ darts G, ∀ i j, m i (L d) ≠ m i (L (R d)) →
      m j (L d) ≠ m j (L (R d)) → i = j)
    {n : ℕ} (hc : CanDelete G n) : k ≤ n := by
  classical
  obtain ⟨c, e, he⟩ := hc
  have pick (i : Fin k) : ∃ d ∈ darts G, m i (L d) ≠ m i (L (R d)) ∧
      ∃ a, e a = (d.1, dest G d) := by
    obtain ⟨d, hd, hm, hi⟩ := odd_boundary H c _ (hodd i)
    obtain ⟨a, ha | ha⟩ := he d hd hm
    · exact ⟨d, hd, hi, a, ha⟩
    · refine ⟨R d, H.mem _ hd, ?_, a, ?_⟩
      · rw [H.inv _ hd]
        exact Ne.symm hi
      · rw [H.tgt _ hd, H.src _ hd, ha]
  choose d prop using pick
  have hd (i) := (prop i).1
  have h (i) := (prop i).2
  choose a ha using fun i => (h i).2
  have inj : Function.Injective a := by
    intro i j hij
    have same : (d i) = d j := by
      have hpair := (ha i).symm.trans ((congrArg e hij).trans (ha j))
      exact dart_unique H.simple (hd i) (hd j) (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2
    apply hsep (d i) (hd i) i j (h i).1
    rw [same]
    exact (h j).1
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a inj

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma maj_up : ∀ a b c x y z : Bool,
    (a = true → x = true) → (b = true → y = true) → (c = true → z = true) →
    maj a b c = true → maj x y z = true := by decide

def vote (G : CubicMap V) (c : V → Bool) (x : V) :=
  maj (c (G.nb x 0)) (c (G.nb x 1)) (c (G.nb x 2))

def put [DecidableEq V] (c : V → Bool) (x : V) (a : Bool) (v : V) :=
  if v = x then a else c v

lemma vote_up [DecidableEq V] (G : CubicMap V) (c : V → Bool) (x y : V) :
    vote G (put c x false) y = true → vote G (put c x true) y = true := by
  unfold vote
  refine maj_up _ _ _ _ _ _ ?_ ?_ ?_ <;> unfold put <;> split_ifs <;> simp

lemma vote_congr (hs : IsSimpleCubic G) {x} (hx : x ∈ G.vertices)
    {c d : V → Bool} (h : ∀ v, v ≠ x → c v = d v) : vote G c x = vote G d x := by
  have hh (i) (hi : i < 3) := h (G.nb x i) (hs (x,i) (dm.mpr ⟨hx,hi⟩)).2.1
  rw [vote, vote, hh 0 (by decide), hh 1 (by decide), hh 2 (by decide)]

lemma settle (hs : IsSimpleCubic G) (c : V → Bool) (x y : V) :
    ∃ a : V → Bool, (∀ v, v ≠ x → v ≠ y → a v = c v) ∧
      ∀ v ∈ G.vertices, v = x ∨ v = y → a v = vote G a v := by
  classical
  by_cases h : x = y
  · subst y
    refine ⟨put c x (vote G c x), ?_, ?_⟩
    · intro v hv _
      simp [put, hv]
    · intro v hv he
      have eq : v = x := he.elim id id
      subst v
      rw [vote_congr hs hv (c := put c x (vote G c x)) (d := c)
        (fun w hw => by simp [put, hw])]
      simp [put]
  let f (b : Bool) := vote G (put c y b) x
  let g (a : Bool) := vote G (put c x a) y
  have mo (u v : Bool) (himp : u = true → v = true) (hgu : g u = true) : g v = true := by
    cases u <;> cases v
    · exact hgu
    · exact vote_up G c x y hgu
    · cases himp rfl
    · exact hgu
  obtain ⟨b, hb⟩ : ∃ b, g (f b) = b := by
    cases h0 : g (f false) with
    | false => exact ⟨false, h0⟩
    | true => exact ⟨true, mo _ _ (vote_up G c y x) h0⟩
  let a := put (put c x (f b)) y b
  refine ⟨a, ?_, ?_⟩
  · intro v hv hw
    simp [a, put, hv, hw]
  · intro v hv he
    rcases he with he | he <;> subst v
    · rw [vote_congr hs hv (c := a) (d := put c y b)
        (fun w hw => by simp [a, put, hw])]
      simp [a, put, h, f]
    · rw [vote_congr hs hv (c := a) (d := put c x (f b))
        (fun w hw => by simp [a, put, hw])]
      change a y = g (f b)
      simp [a, put, hb]

set_option maxHeartbeats 2000000 in
lemma one_at (c : V → Bool) (d e : V × ℕ) (hd : d ∈ darts G) (he : e ∈ darts G)
    (hv : c d.1 = vote G c d.1) (hs : d.1 = e.1)
    (h1 : c d.1 ≠ c (dest G d)) (h2 : c e.1 ≠ c (dest G e)) : d = e := by
  have h := (dm.mp hd).2
  have k := (dm.mp he).2
  rw [← hs] at h2
  unfold dest at h1 h2
  rw [← hs] at h2
  rw [hv] at h1 h2
  refine Prod.ext hs ?_
  have m : ∀ a b c : Bool, (maj a b c ≠ a → maj a b c ≠ b → False) ∧
      (maj a b c ≠ a → maj a b c ≠ c → False) ∧
      (maj a b c ≠ b → maj a b c ≠ c → False) := by decide
  unfold vote at h1 h2
  obtain ⟨m1,m2,m3⟩ := m (c (G.nb d.1 0)) (c (G.nb d.1 1)) (c (G.nb d.1 2))
  have hi : d.2 = 0 ∨ d.2 = 1 ∨ d.2 = 2 := by omega
  have hj : e.2 = 0 ∨ e.2 = 1 ∨ e.2 = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    rw [hi] at h1 <;> rw [hj] at h2
  all_goals
    first
    | exact hi.trans hj.symm
    | exact False.elim (m1 h1 h2)
    | exact False.elim (m1 h2 h1)
    | exact False.elim (m2 h1 h2)
    | exact False.elim (m2 h2 h1)
    | exact False.elim (m3 h1 h2)
    | exact False.elim (m3 h2 h1)

def Linked (G : CubicMap V) : Prop :=
  ∀ c : V → Bool, (∀ d ∈ darts G, c d.1 = c (dest G d)) →
    ∀ x ∈ G.vertices, ∀ y ∈ G.vertices, c x = c y

def hits (G : CubicMap V) (v : V) (d : V × ℕ) : Prop :=
  d.1 = v ∨ dest G d = v

lemma hit_unique (H : MapOk G L R) {c : V → Bool} {v : V} (hv : c v = vote G c v)
    {d e : V × ℕ} (hd : d ∈ darts G) (he : e ∈ darts G)
    (h1 : c d.1 ≠ c (dest G d)) (h2 : c e.1 ≠ c (dest G e))
    (u : hits G v d) (w : hits G v e) : d = e ∨ R d = e := by
  have rd := H.mem d hd
  have re := H.mem e he
  have c1 : c (R d).1 ≠ c (dest G (R d)) := by
    rw [H.tgt _ hd, H.src _ hd]
    exact Ne.symm h1
  have c2 : c (R e).1 ≠ c (dest G (R e)) := by
    rw [H.tgt _ he, H.src _ he]
    exact Ne.symm h2
  have tie (p q : V × ℕ) (hp : p ∈ darts G) (hq : q ∈ darts G)
      (cp : c p.1 ≠ c (dest G p)) (cq : c q.1 ≠ c (dest G q))
      (vp : p.1 = v) (vq : q.1 = v) : p = q :=
    one_at c p q hp hq (by rw [vp, hv]) (vp.trans vq.symm) cp cq
  rcases u with u | u <;> rcases w with w | w
  · exact Or.inl (tie d e hd he h1 h2 u w)
  · right
    rw [tie d (R e) hd re h1 c2 u ((H.src _ he).trans w), H.inv _ he]
  · exact Or.inr (tie (R d) e rd he c1 h2 ((H.src _ hd).trans u) w)
  · left
    have h := tie (R d) (R e) rd re c1 c2 ((H.src _ hd).trans u) ((H.src _ he).trans w)
    have t := congrArg R h
    rwa [H.inv _ hd, H.inv _ he] at t

lemma no_small_cut (H : MapOk G L R) (x y : V) (c : V → Bool)
    (good : ∀ v ∈ G.vertices, v = x ∨ v = y → c v = vote G c v)
    (cover : ∀ d ∈ darts G, c d.1 ≠ c (dest G d) → hits G x d ∨ hits G y d) :
    ∀ d ∈ darts G, c d.1 = c (dest G d) := by
  intro d hd
  by_contra cd
  obtain ⟨e, he, le, ce, ned⟩ := mate H c hd cd
  have rd := H.mem d hd
  have cr : c (R d).1 ≠ c (dest G (R d)) := by
    rw [H.tgt _ hd, H.src _ hd]
    exact Ne.symm cd
  obtain ⟨f, hf, lf, cf, nfr⟩ := mate H c rd cr
  have diff : L (R d) ≠ L d := by rw [H.right _ hd]; exact H.diff _ hd
  have disj (z : V) (hz : z = x ∨ z = y) (p q : V × ℕ) (hp : p ∈ darts G) (hq : q ∈ darts G)
      (cp : c p.1 ≠ c (dest G p)) (cq : c q.1 ≠ c (dest G q))
      (u : hits G z p) (w : hits G z q) : p = q ∨ R p = q := by
    have vz : z ∈ G.vertices := by
      rcases u with t | t
      · rw [← t]
        exact (dm.mp hp).1
      · rw [← t]
        exact (H.simple _ hp).1
    exact hit_unique H (good z vz hz) hp hq cp cq u w
  have de (z) (hz : z = x ∨ z = y) (u : hits G z d) (w : hits G z e) : False := by
    rcases disj z hz d e hd he cd ce u w with h | h
    · exact ned h.symm
    · exact diff ((congrArg L h).trans le)
  have df (z) (hz : z = x ∨ z = y) (u : hits G z d) (w : hits G z f) : False := by
    rcases disj z hz d f hd hf cd cf u w with h | h
    · exact diff (lf.symm.trans (congrArg L h.symm))
    · exact nfr h.symm
  have ef (z) (hz : z = x ∨ z = y) (u : hits G z e) (w : hits G z f) : False := by
    rcases disj z hz e f he hf ce cf u w with h | h
    · exact diff (lf.symm.trans ((congrArg L h.symm).trans le))
    · exact ned (H.unique e he d hd le ((congrArg L h).trans lf))
  have xx : x = x ∨ x = y := Or.inl rfl
  have yy : y = x ∨ y = y := Or.inr rfl
  rcases cover d hd cd with u | u <;> rcases cover e he ce with w | w
  · exact de x xx u w
  · exact (cover f hf cf).elim (df x xx u) (ef y yy w)
  · exact (cover f hf cf).elim (ef x xx w) (df y yy u)
  · exact de y yy u w

lemma strong (H : MapOk G L R) (con : Linked G) (size : 4 ≤ G.vertices.card) :
    ThreeConnected G := by
  classical
  refine ⟨size, ?_⟩
  intro del hdel c h u hu hud v hv hvd
  by_cases h0 : del.card = 0
  · have emp := card_eq_zero.mp h0
    exact con c (fun d hd => h d hd (by simp [emp]) (by simp [emp])) u hu v hv
  obtain ⟨x, y, eq⟩ : ∃ x y : V, del = {x,y} := by
    by_cases h1 : del.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      exact ⟨x,x,by simp⟩
    · obtain ⟨x,y,_,he⟩ := card_eq_two.mp (show del.card = 2 by omega)
      exact ⟨x,y,he⟩
  obtain ⟨a, ha, good⟩ := settle H.simple c x y
  have same (w) (hw : w ∉ del) : a w = c w := by
    simp only [eq, mem_insert, mem_singleton, not_or] at hw
    exact ha w hw.1 hw.2
  have cover (d : V × ℕ) (hd : d ∈ darts G) (cd : a d.1 ≠ a (dest G d)) :
      hits G x d ∨ hits G y d := by
    by_contra hn
    have p : d.1 ∉ del := by
      simp only [eq, mem_insert, mem_singleton]
      rintro (p | p)
      · exact hn (Or.inl (Or.inl p))
      · exact hn (Or.inr (Or.inl p))
    have q : dest G d ∉ del := by
      simp only [eq, mem_insert, mem_singleton]
      rintro (q | q)
      · exact hn (Or.inl (Or.inr q))
      · exact hn (Or.inr (Or.inr q))
    apply cd
    rw [same _ p, same _ q]
    exact h d hd p q
  rw [← same _ hud, ← same _ hvd]
  exact con a (no_small_cut H x y a good cover) u hu v hv

end Maps

/- Coordinates. The top row is numbered t, so the height is t+1.
The width is 2q. Faces in the two disks are rows 0 and t+1. -/

abbrev Node := ℕ × ℕ × ℤ
abbrev Arc := Node × ℕ
abbrev Region := ℕ × ℤ

structure Strip where
  t : ℕ
  b : ℕ
  q : ℤ
  tall : 1 ≤ t
  low : 1 ≤ b
  high : b ≤ 3
  align : (t+1) % 3 = b % 3
  wide : 2 * ((t : ℤ) + b) + 12 ≤ q
  phase : q % 3 = 0

namespace Strip

noncomputable section
open scoped Classical

variable (s : Strip)

lemma bounds : 1 ≤ s.t ∧ 1 ≤ s.b ∧ s.b ≤ 3 ∧ s.b ≤ s.t + 1 ∧
    (s.t ≠ 1 ∨ s.b = 2) ∧ 18 ≤ s.q ∧ 2 * ((s.t : ℤ) + s.b) + 12 ≤ s.q := by
  have := s.tall
  have := s.low
  have := s.high
  have := s.align
  have := s.wide
  omega

def marked (i : ℤ) : Prop := i ≤ 2 ∨ (s.q ≤ i ∧ i ≤ s.q+2)

def upper (i : ℤ) : Prop :=
  ((s.b : ℤ) ≤ i ∧ i ≤ (s.b : ℤ)+2) ∨
  (s.q+s.b ≤ i ∧ i ≤ s.q+s.b+2)

def valid (j a : ℕ) (i : ℤ) : Prop :=
  j ≤ s.t ∧ a ≤ 1 ∧ 0 ≤ i ∧ i < 2*s.q ∧
    (j ≠ 0 ∨ a ≠ 0 ∨ ¬s.marked i) ∧ (j ≠ s.t ∨ a ≠ 1 ∨ ¬s.upper i)

def inc (i : ℤ) := if i+1 = 2*s.q then 0 else i+1
def dec (i : ℤ) := if i = 0 then 2*s.q-1 else i-1
def mir (c i : ℤ) := if i ≤ c then c-i else 2*s.q+c-i
def adv (c i : ℤ) := if i+c < 2*s.q then i+c else i+c-2*s.q
def cap (i : ℤ) : ℤ := min s.q (min (max 3 i) (max 3 (2*s.q+3-i))) - 3

def coord (j : ℕ) (i : ℤ) : ℤ :=
  if j = 0 then s.cap i else if j = s.t+1 then s.cap (s.mir (s.b+3 : ℤ) i) else i

def faceAt (j : ℕ) (i : ℤ) : Region := (j, s.coord j i)

def label : Arc → Region
  | ((j, 0, i), 0) => s.faceAt j i
  | ((j, 0, i), 1) => s.faceAt j (s.inc i)
  | ((j, 0, i), 2) => s.faceAt (j+1) i
  | ((j, 1, i), 0) => s.faceAt (j+1) (s.inc i)
  | ((j, 1, i), 1) => s.faceAt (j+1) i
  | ((j, 1, i), 2) => s.faceAt j (s.inc i)
  | _ => (0,0)

def reverse : Arc → Arc
  | ((j, 0, i), 0) =>
    if j = 0 then ((0,0,s.mir 2 i),0) else ((j-1,1,i),0)
  | ((j, 0, i), 1) =>
    if j = s.t ∧ s.upper i then ((j,0,s.inc i),2) else ((j,1,i),1)
  | ((j, 0, i), 2) =>
    if j = s.t ∧ s.upper (s.dec i) then ((j,0,s.dec i),1) else ((j,1,s.dec i),2)
  | ((j, 1, i), 0) =>
    if j = s.t then ((j,1,s.mir (2*s.b+2 : ℤ) i),0) else ((j+1,0,i),0)
  | ((j, 1, i), 1) =>
    if j = 0 ∧ s.marked i then ((j,1,s.dec i),2) else ((j,0,i),1)
  | ((j, 1, i), 2) =>
    if j = 0 ∧ s.marked (s.inc i) then ((j,1,s.inc i),1) else ((j,0,s.inc i),2)
  | d => d

def graph : CubicMap Node where
  vertices := (range (s.t+1) ×ˢ (range 2 ×ˢ Ico (0 : ℤ) (2*s.q))).filter
    fun v => s.valid v.1 v.2.1 v.2.2
  nb v p := (s.reverse (v,p)).1

lemma vertex {j a : ℕ} {i : ℤ} : (j,a,i) ∈ s.graph.vertices ↔ s.valid j a i := by
  simp only [graph, mem_filter, mem_product, mem_Ico, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨⟨Nat.lt_succ_of_le h.1,
    Nat.lt_succ_of_le h.2.1, h.2.2.1, h.2.2.2.1⟩, h⟩⟩

lemma arc {j a p : ℕ} {i : ℤ} :
    ((j,a,i),p) ∈ darts s.graph ↔ s.valid j a i ∧ p < 3 := by
  simp only [dm, vertex]

lemma dst (d : Arc) : dest s.graph d = (s.reverse d).1 := rfl

lemma nbr (v : Node) (i) : s.graph.nb v i = (s.reverse (v,i)).1 := rfl

lemma order_bound (N : ℕ) (h : (N : ℤ) ≤ s.q) : N ≤ s.graph.vertices.card := by
  have bal := s.bounds
  let f (a : ℕ) : Node := (0,1,a)
  have hm : Set.MapsTo f (↑(range N)) (↑s.graph.vertices) := by
    intro i hi
    have hi' : i < N := mem_range.mp hi
    change (0,1,(i : ℤ)) ∈ s.graph.vertices
    rw [vertex, valid]
    omega
  have inj : Set.InjOn f (↑(range N)) := by
    intro i _ j _ eq
    simpa [f] using eq
  simpa only [card_range] using card_le_card_of_injOn f hm inj

lemma ports {p : ℕ} (h : p < 3) : p = 0 ∨ p = 1 ∨ p = 2 := by omega

lemma kinds {a j : ℕ} {i : ℤ} (h : s.valid j a i) : a = 0 ∨ a = 1 := by
  unfold valid at h
  omega

lemma tr0 (v : Node) : turn (v,0) = (v,1) := by simp [turn]
lemma tr1 (v : Node) : turn (v,1) = (v,2) := by simp [turn]
lemma tr2 (v : Node) : turn (v,2) = (v,0) := by simp [turn]

set_option maxHeartbeats 2000000 in
lemma gap {j : ℕ} {i : ℤ} (hj : j ≤ s.t+1) (hi : 0 ≤ i) (hu : i < 2*s.q) :
    s.coord j i = s.coord j (s.inc i) ↔
    (j = 0 ∧ s.marked i) ∨ (j = s.t+1 ∧ s.upper i) := by
  have hb := s.bounds
  by_cases h : j = 0
  · simp only [coord, if_pos h, cap, inc, marked, upper]
    omega
  by_cases k : j = s.t+1
  · simp only [coord, if_neg h, if_pos k, cap, mir, inc, marked, upper]
    omega
  simp only [coord, if_neg h, if_neg k, inc, marked, upper]
  omega

set_option maxHeartbeats 2000000 in
lemma outside {j : ℕ} {i : ℤ} (hj : j ≤ s.t+1) (hi : 0 ≤ i) (hu : i < 2*s.q)
    (h : (j = 0 ∧ ¬s.marked i) ∨ (j = s.t+1 ∧ ¬s.upper i)) :
    let c : ℤ := if j = 0 then 2 else 2*s.b+2
    s.coord j (s.mir c i) = s.coord j (s.inc i) ∧
    s.coord j (s.inc (s.mir c i)) = s.coord j i := by
  have hb := s.bounds
  rcases h with ⟨h,hm⟩ | ⟨h,hm⟩
  · simp only [marked] at hm
    simp only [coord, if_pos h, cap, mir, inc]
    omega
  · have hn : j ≠ 0 := by omega
    simp only [upper] at hm
    simp only [coord, if_neg hn, if_pos h, cap, mir, inc]
    omega

set_option maxHeartbeats 2000000 in
lemma reverse_data (d : Arc) (hd : d ∈ darts s.graph) :
    s.reverse d ∈ darts s.graph ∧ s.reverse (s.reverse d) = d ∧ (s.reverse d).1 ≠ d.1 := by
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hb := s.bounds
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  all_goals
    simp only [reverse]
    split_ifs <;> simp only [arc, valid, Ne, Prod.mk.injEq]
    all_goals
      try split_ifs
    all_goals
      simp (config := {failIfUnchanged := false}) only
        [valid, marked, upper, inc, dec, mir, Ne, Prod.mk.injEq] at *
      try grind

set_option maxHeartbeats 1600000 in
lemma distinct (v : Node) (hv : v ∈ s.graph.vertices) :
    s.graph.nb v 0 ≠ s.graph.nb v 1 ∧ s.graph.nb v 0 ≠ s.graph.nb v 2 ∧
    s.graph.nb v 1 ≠ s.graph.nb v 2 := by
  rcases v with ⟨j,a,i⟩
  rw [vertex] at hv
  have hb := s.bounds
  rcases s.kinds hv with rfl | rfl <;> simp only [nbr, reverse] <;> split_ifs <;>
    simp only [valid, upper, marked, inc, dec, mir, Ne, Prod.mk.injEq] at * <;> omega

lemma simple : IsSimpleCubic s.graph := by
  intro d hd
  obtain ⟨h1,h2,h3⟩ := s.reverse_data d hd
  have hv := (dm.mp hd).1
  refine ⟨(dm.mp h1).1, h3, ?_, (s.reverse d).2, (dm.mp h1).2, ?_⟩
  · intro j hj eq
    obtain ⟨a,b,c⟩ := s.distinct d.1 hv
    unfold dest at eq
    rcases ports hj with rfl | rfl | rfl <;>
      rcases ports (dm.mp hd).2 with he | he | he <;> rw [he] at eq ⊢
    all_goals
      first
      | rfl
      | exact (a eq).elim
      | exact (a eq.symm).elim
      | exact (b eq).elim
      | exact (b eq.symm).elim
      | exact (c eq).elim
      | exact (c eq.symm).elim
  · exact congrArg Prod.fst h2

lemma different (d : Arc) (hd : d ∈ darts s.graph) : s.label (turn d) ≠ s.label d := by
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hb := s.bounds
  have hj := hv.1
  have gj := s.gap (j := j) (by omega : j ≤ s.t+1) hv.2.2.1 hv.2.2.2.1
  have gk := s.gap (j := j+1) (by have := hv.1; omega) hv.2.2.1 hv.2.2.2.1
  intro he
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
    simp only [tr0, tr1, tr2, label, faceAt, Prod.mk.injEq] at he
  all_goals
    first
    | omega
    | (have := gj.mp he.2; simp only [valid, marked, upper] at hv this; omega)
    | (have := gj.mp he.2.symm; simp only [valid, marked, upper] at hv this; omega)
    | (have := gk.mp he.2; simp only [valid, marked, upper] at hv this; omega)
    | (have := gk.mp he.2.symm; simp only [valid, marked, upper] at hv this; omega)

set_option maxHeartbeats 1800000 in
lemma follows (d : Arc) (hd : d ∈ darts s.graph) :
    s.label (turn (s.reverse d)) = s.label d := by
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hb := s.bounds
  have hj := hv.1
  have hi := hv.2.2.1
  have hu := hv.2.2.2.1
  have di : s.inc (s.dec i) = i := by unfold inc dec; omega
  have hd0 : 0 ≤ s.dec i := by unfold dec; omega
  have hd1 : s.dec i < 2*s.q := by unfold dec; omega
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  · by_cases hj0 : j = 0
    · subst j
      have nm : ¬s.marked i := by
        rcases hv.2.2.2.2.1 with h | h | h <;> first | exact h | contradiction
      have eq := (s.outside (j := 0) (by omega) hi hu (.inl ⟨rfl,nm⟩)).2
      simp only [reverse, if_pos rfl, tr0, label, faceAt]
      exact Prod.ext rfl eq
    · simp only [reverse, if_neg hj0, tr0, label, show j-1+1 = j by omega]
  · simp only [reverse]
    split_ifs <;> simp only [tr0, tr1, tr2, label, faceAt]
  · simp only [reverse]
    split_ifs with hm
    · have eq := (s.gap (j := j+1) (by omega) hd0 hd1).mpr
        (.inr ⟨by omega,hm.2⟩)
      rw [di] at eq
      simp only [tr0, tr1, tr2, label, faceAt]
      exact Prod.ext rfl eq
    · simp only [tr0, tr1, tr2, label, di]
  · by_cases htop : j = s.t
    · have nu : ¬s.upper i := by
        rcases hv.2.2.2.2.2 with h | h | h <;> first | exact h | contradiction
      have eq := (s.outside (j := j+1) (by omega) hi hu (.inr ⟨by omega,nu⟩)).1
      have nz : j+1 ≠ 0 := by omega
      simp only [if_neg nz] at eq
      simp only [reverse, if_pos htop, tr0, label, faceAt]
      exact Prod.ext rfl eq
    · simp only [reverse, if_neg htop, tr0, label]
  · simp only [reverse]
    split_ifs with hm
    · simp only [tr0, tr1, tr2, label, di]
    · simp only [tr0, tr1, tr2, label, faceAt]
  · simp only [reverse]
    split_ifs with hm
    · have eq := (s.gap (j := j) (by omega) (show 0 ≤ s.inc i by unfold inc; omega)
        (show s.inc i < 2*s.q by unfold inc; omega)).mpr (.inl hm)
      simp only [tr0, tr1, tr2, label, faceAt]
      exact Prod.ext rfl eq.symm
    · simp only [tr0, tr1, tr2, label, faceAt]

lemma bot_code (i : ℤ) (h : 0 ≤ i) (hi : i < 2*s.q) (hm : ¬s.marked i) :
    s.cap i = (if i < s.q then i-3 else 2*s.q-i) ∧
    s.cap (s.inc i) = (if i < s.q then i-2 else 2*s.q-1-i) := by
  have hb := s.bounds
  unfold marked at hm
  unfold cap inc
  omega

lemma bot_inj {i k : ℤ} (h : 0 ≤ i) (hi : i < 2*s.q) (hm : ¬s.marked i)
    (h' : 0 ≤ k) (hk : k < 2*s.q) (hn : ¬s.marked k)
    (e : s.cap i = s.cap k) (f : s.cap (s.inc i) = s.cap (s.inc k)) : i = k := by
  have := s.bot_code i h hi hm
  have := s.bot_code k h' hk hn
  omega

lemma top_code (i : ℤ) (h : 0 ≤ i) (hi : i < 2*s.q) (hm : ¬s.upper i) :
    let k := s.mir (s.b+2 : ℤ) i
    0 ≤ k ∧ k < 2*s.q ∧ ¬s.marked k ∧
    s.mir (s.b+3 : ℤ) i = s.inc k ∧ s.mir (s.b+3 : ℤ) (s.inc i) = k := by
  have hb := s.bounds
  simp only [upper, mir, marked, inc] at *
  omega

lemma u_inj {j : ℕ} {i k : ℤ} (vi : s.valid j 0 i) (vk : s.valid j 0 k)
    (e : s.coord j i = s.coord j k) (f : s.coord j (s.inc i) = s.coord j (s.inc k)) :
    i = k := by
  have hj := vi.1
  by_cases h : j = 0
  · simp only [coord, if_pos h] at e f
    exact s.bot_inj vi.2.2.1 vi.2.2.2.1
      (by simp only [valid,marked] at vi ⊢; omega) vk.2.2.1 vk.2.2.2.1
      (by simp only [valid,marked] at vk ⊢; omega) e f
  · simpa only [coord, if_neg h, if_neg (show j ≠ s.t+1 by omega)] using e

lemma d_inj {j : ℕ} {i k : ℤ} (vi : s.valid j 1 i) (vk : s.valid j 1 k)
    (e : s.coord (j+1) i = s.coord (j+1) k)
    (f : s.coord (j+1) (s.inc i) = s.coord (j+1) (s.inc k)) : i = k := by
  have hb := s.bounds
  by_cases h : j+1 = s.t+1
  · obtain ⟨ai,bi,ci,di,ei⟩ := s.top_code i vi.2.2.1 vi.2.2.2.1
      (by simp only [valid,upper] at vi ⊢; omega)
    obtain ⟨ak,bk,ck,dk,ek⟩ := s.top_code k vk.2.2.1 vk.2.2.2.1
      (by simp only [valid,upper] at vk ⊢; omega)
    simp only [coord, if_neg (show j+1 ≠ 0 by omega), if_pos h, di, ei, dk, ek] at e f
    have same := s.bot_inj ai bi ci ak bk ck f e
    unfold mir at same
    have := vi.2.2.1
    have := vk.2.2.1
    have := vi.2.2.2.1
    have := vk.2.2.2.1
    omega
  · simpa only [coord, if_neg (show j+1 ≠ 0 by omega), if_neg h] using e

lemma interior (j : ℕ) (h : 0 < j) (k : j ≤ s.t) (i : ℤ) :
    s.coord j i = i := by
  simp only [coord, if_neg (show j ≠ 0 by omega), if_neg (show j ≠ s.t+1 by omega)]

lemma inc_inj {i k : ℤ} (a : 0 ≤ i) (b : i < 2*s.q) (c : 0 ≤ k) (d : k < 2*s.q)
    (e : s.inc i = s.inc k) : i = k := by
  unfold inc at e
  omega

lemma horiz_cross {j n : ℕ} {i k : ℤ} (vi : s.valid j 0 i) (vk : s.valid n 1 k)
    (h : j = n+1) (e : s.coord j i = s.coord (n+1) (s.inc k))
    (f : s.coord j (s.inc i) = s.coord (n+1) k) : False := by
  have hb := s.bounds
  rw [← h] at e f
  simp only [s.interior j (by omega) vi.1, inc] at e f
  omega

lemma diag_inj {j : ℕ} {i k : ℤ} {a c : ℕ} (vi : s.valid j a i) (vk : s.valid j c k)
    (e : s.coord j (s.inc i) = s.coord j (s.inc k))
    (f : s.coord (j+1) i = s.coord (j+1) k) : i = k := by
  have hb := s.bounds
  by_cases h : j = 0
  · simpa only [s.interior (j+1) (by omega) (by omega)] using f
  simp only [s.interior j (by omega) vi.1] at e
  exact s.inc_inj vi.2.2.1 vi.2.2.2.1 vk.2.2.1 vk.2.2.2.1 e

lemma vert_inj {j : ℕ} {i k : ℤ} (hj : j ≤ s.t)
    (e : s.coord j i = s.coord j k) (f : s.coord (j+1) i = s.coord (j+1) k) :
    i = k := by
  have hb := s.bounds
  by_cases h : j = 0
  · simpa only [s.interior (j+1) (by omega) (by omega)] using f
  simpa only [s.interior j (by omega) hj] using e

lemma diag_up {j : ℕ} {i k : ℤ} (vi : s.valid j 0 i) (vk : s.valid j 1 k)
    (e : s.coord j (s.inc i) = s.coord j (s.inc k))
    (f : s.coord (j+1) i = s.coord (j+1) (s.inc k)) : False := by
  have hb := s.bounds
  have hj := vi.1
  by_cases h : j = 0
  · simp only [s.interior (j+1) (by omega) (by omega)] at f
    rw [← f] at e
    have p := (s.gap (j := j) (by omega) vi.2.2.1 vi.2.2.2.1).mp e.symm
    simp only [valid, marked, upper] at vi p
    omega
  simp only [s.interior j (by omega) vi.1] at e
  have z := s.inc_inj vi.2.2.1 vi.2.2.2.1 vk.2.2.1 vk.2.2.2.1 e
  subst i
  have p := (s.gap (j := j+1) (by omega) vk.2.2.1 vk.2.2.2.1).mp f
  simp only [valid, marked, upper] at vk p
  omega

lemma diag_down {j : ℕ} {i k : ℤ} (vi : s.valid j 0 i) (vk : s.valid j 1 k)
    (e : s.coord j i = s.coord j (s.inc k))
    (f : s.coord (j+1) i = s.coord (j+1) k) : False := by
  have hb := s.bounds
  have hj := vi.1
  by_cases h : j = 0
  · simp only [s.interior (j+1) (by omega) (by omega)] at f
    subst k
    have p := (s.gap (j := j) (by omega) vi.2.2.1 vi.2.2.2.1).mp e
    simp only [valid, marked, upper] at vi p
    omega
  simp only [s.interior j (by omega) vi.1] at e
  rw [e] at f
  have p := (s.gap (j := j+1) (by omega) vk.2.2.1 vk.2.2.2.1).mp f.symm
  simp only [valid, marked, upper] at vk p
  omega

set_option maxHeartbeats 2400000 in
lemma label_unique (d : Arc) (hd : d ∈ darts s.graph) (u : Arc) (hu : u ∈ darts s.graph)
    (e : s.label d = s.label u) (f : s.label (turn d) = s.label (turn u)) : d = u := by
  rcases d with ⟨⟨j,a,i⟩,p⟩
  rcases u with ⟨⟨n,c,k⟩,z⟩
  obtain ⟨vi,hp⟩ := s.arc.mp hd
  obtain ⟨vk,hz⟩ := s.arc.mp hu
  rcases s.kinds vi with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
    rcases s.kinds vk with rfl | rfl <;> rcases ports hz with rfl | rfl | rfl <;>
    simp only [tr0, tr1, tr2, label, faceAt, Prod.mk.injEq] at e f ⊢
  · have hn : n = j := by omega
    subst n
    have hik := s.u_inj vi vk e.2 f.2
    simp [hik]
  · omega
  · omega
  · exact (s.horiz_cross vi vk e.1 e.2 f.2).elim
  · omega
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    have hik := s.diag_inj vi vk e.2 f.2
    simp [hik]
  · omega
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    exact (s.diag_up vi vk e.2 f.2).elim
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    have hik := s.vert_inj vi.1 f.2 e.2
    simp [hik]
  · omega
  · have hn : n = j := by omega
    subst n
    exact (s.diag_down vi vk f.2 e.2).elim
  · omega
  · exact (s.horiz_cross vk vi e.1.symm e.2.symm f.2.symm).elim
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    have hik := s.d_inj vi vk f.2 e.2
    simp [hik]
  · omega
  · omega
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    exact (s.diag_down vk vi f.2.symm e.2.symm).elim
  · omega
  · have hn : n = j := by omega
    subst n
    have hik := s.diag_inj vi vk f.2 e.2
    simp [hik]
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    exact (s.diag_up vk vi e.2.symm f.2.symm).elim
  · omega
  · omega
  · omega
  · have hn : n = j := by omega
    subst n
    have hik := s.inc_inj vi.2.2.1 vi.2.2.2.1 vk.2.2.1 vk.2.2.2.1 (s.vert_inj vi.1 e.2 f.2)
    simp [hik]

lemma drawing : MapOk s.graph s.label s.reverse where
  simple := s.simple
  mem d hd := (s.reverse_data d hd).1
  inv d hd := (s.reverse_data d hd).2.1
  src d _ := rfl
  along := s.follows
  diff := s.different
  unique d hd e he h h' := by
    have a := s.follows _ (s.reverse_data d hd).1
    have b := s.follows _ (s.reverse_data e he).1
    rw [(s.reverse_data d hd).2.1] at a
    rw [(s.reverse_data e he).2.1] at b
    exact s.label_unique d hd e he h (a.trans (h'.trans b.symm))

lemma down {j : ℕ} {i : ℤ} (hj : j < s.t) (hi : 0 ≤ i) (hi' : i < 2*s.q) :
    s.valid j 1 i := by unfold valid; omega

lemma up {j : ℕ} {i : ℤ} (hj : 0 < j) (ht : j ≤ s.t) (hi : 0 ≤ i) (hi' : i < 2*s.q) :
    s.valid j 0 i := by unfold valid; omega

set_option maxHeartbeats 2000000 in
lemma linked : Linked s.graph := by
  intro c hc
  have hb := s.bounds
  have edge {j a : ℕ} {i : ℤ} (h : s.valid j a i) (p) (hp : p < 3) :
      c (j,a,i) = c (s.reverse ((j,a,i),p)).1 :=
    hc _ (s.arc.mpr ⟨h,hp⟩)
  have vert (j : ℕ) (i : ℤ) (hj : j < s.t) (hi : 0 ≤ i) (hu : i < 2*s.q) :
      c (j,1,i) = c (j+1,0,i) := by
    have e := edge (s.down hj hi hu) 0 (by decide)
    simpa only [reverse, if_neg (ne_of_lt hj)] using e
  have row (j : ℕ) (hj : j < s.t) (i : ℕ) (hu : (i : ℤ) < 2*s.q) :
      c (j,1,(i : ℤ)) = c (j,1,0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let w : ℤ := ↑(i+1)
      have hi : 0 ≤ w := by dsimp [w]; omega
      have hw : s.dec w = (i : ℤ) := by unfold dec w; omega
      have e := edge (s.down hj hi hu) 1 (by decide)
      refine Eq.trans ?_ (ih (by omega))
      change c (j,1,w) = _
      by_cases bad : j = 0 ∧ s.marked w
      · simpa only [reverse, if_pos bad, hw] using e
      · have vu : s.valid j 0 w := by
          unfold valid
          have hw' : w < 2*s.q := hu
          unfold marked at bad ⊢
          omega
        have f := edge vu 2 (by decide)
        have hn : ¬(j = s.t ∧ s.upper (s.dec w)) := fun t => (ne_of_lt hj) t.1
        simp only [reverse, if_neg bad] at e
        simp only [reverse, if_neg hn] at f
        rw [hw] at f
        exact e.trans f
  have spine (j : ℕ) (hj : j < s.t) : c (j,1,0) = c (0,1,0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have a := edge (s.down hj (i := 0) (by omega) (by omega)) 1 (by decide)
      have hn : ¬(j+1 = 0 ∧ s.marked 0) := fun z => by omega
      simp only [reverse, if_neg hn] at a
      exact a.trans ((vert j 0 (by omega) (by omega) (by omega)).symm.trans (ih (by omega)))
  have allD (j : ℕ) (i : ℤ) (hj : j < s.t) (hi : 0 ≤ i) (hu : i < 2*s.q) :
      c (j,1,i) = c (0,1,0) := by
    have a := row j hj i.toNat (by omega)
    rw [Int.toNat_of_nonneg hi] at a
    exact a.trans (spine j hj)
  have allU (j : ℕ) (i : ℤ) (hj : 0 < j) (ht : j ≤ s.t) (hi : 0 ≤ i) (hu : i < 2*s.q) :
      c (j,0,i) = c (0,1,0) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj)
    exact (vert n i (by omega) hi hu).symm.trans (allD n i (by omega) hi hu)
  have allV (v : Node) (hv : v ∈ s.graph.vertices) : c v = c (0,1,0) := by
    rcases v with ⟨j,a,i⟩
    rw [vertex] at hv
    have hj := hv.1
    have hi := hv.2.2.1
    have hu := hv.2.2.2.1
    rcases s.kinds hv with rfl | rfl
    · by_cases h : 0 < j
      · exact allU j i h hj hi hu
      have e := edge hv 1 (by decide)
      have hn : ¬(j = s.t ∧ s.upper i) := fun z => by omega
      simp only [reverse, if_neg hn] at e
      exact e.trans (allD j i (by omega) hi hu)
    · by_cases h : j < s.t
      · exact allD j i h hi hu
      have e := edge hv 1 (by decide)
      have hn : ¬(j = 0 ∧ s.marked i) := fun z => by omega
      simp only [reverse, if_neg hn] at e
      exact e.trans (allU j i (by omega) hj hi hu)
  intro u hu v hv
  exact (allV u hu).trans (allV v hv).symm

def flip (v : Node) : Node := (s.t-v.1, 1-v.2.1, s.mir (s.b+2 : ℤ) v.2.2)

def flipArc (d : Arc) : Arc := (s.flip d.1,d.2)

set_option maxHeartbeats 2000000 in
lemma flip_vertex (v : Node) (hv : v ∈ s.graph.vertices) :
    s.flip v ∈ s.graph.vertices ∧ s.flip (s.flip v) = v := by
  have hb := s.bounds
  rcases v with ⟨j,a,i⟩
  simp only [flip, vertex, valid, upper, marked, mir, Prod.mk.injEq] at hv ⊢
  omega

lemma flip_mem (d : Arc) (hd : d ∈ darts s.graph) : s.flipArc d ∈ darts s.graph :=
  dm.mpr ⟨(s.flip_vertex _ (dm.mp hd).1).1, (dm.mp hd).2⟩

lemma flip_twice (d : Arc) (hd : d ∈ darts s.graph) : s.flipArc (s.flipArc d) = d :=
  Prod.ext (s.flip_vertex _ (dm.mp hd).1).2 rfl

set_option maxHeartbeats 3000000 in
lemma flip_nb (v : Node) (hv : v ∈ s.graph.vertices) (p) (hp : p < 3) :
    s.flip (s.graph.nb v p) = s.graph.nb (s.flip v) p := by
  have hb := s.bounds
  rcases v with ⟨j,a,i⟩
  rw [vertex] at hv
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  all_goals
    simp only [nbr, flip, show (1:ℕ)-0 = 1 by rfl, show (1:ℕ)-1 = 0 by rfl, reverse]
    split_ifs <;> dsimp only <;>
      simp (config := {failIfUnchanged := false}) only
        [valid, upper, marked, inc, dec, mir, Prod.mk.injEq] at * <;> grind

lemma mirror1 {i : ℤ} (hi : 0 ≤ i) (hu : i < 2*s.q) :
    s.mir (s.b+3 : ℤ) (s.inc (s.mir (s.b+2 : ℤ) i)) = i ∧
    s.mir (s.b+3 : ℤ) (s.mir (s.b+2 : ℤ) i) = s.inc i := by
  have hb := s.bounds
  unfold inc mir
  omega

set_option maxHeartbeats 2000000 in
lemma flip_bottom (d : Arc) (hd : d ∈ darts s.graph) (z : ℤ) :
    s.label (s.flipArc d) = (s.t+1,z) ↔ s.label d = (0,z) := by
  have hb := s.bounds
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hj := hv.1
  obtain ⟨m1,m2⟩ := s.mirror1 hv.2.2.1 hv.2.2.2.1
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
    simp only [flipArc, flip, show (1:ℕ)-0 = 1 by rfl, show (1:ℕ)-1 = 0 by rfl,
      label, faceAt, Prod.mk.injEq]
  all_goals
    by_cases h : j = 0
    · subst j
      simp only [coord, Nat.sub_zero, if_pos rfl, if_neg (show s.t+1 ≠ 0 by omega), m1, m2]
      grind
    · constructor <;> intro h' <;> omega

lemma disk_equal (z : ℤ) :
    (faceDarts s.graph s.label (0,z)).card =
      (faceDarts s.graph s.label (s.t+1,z)).card := by
  refine card_bij' (fun d _ => s.flipArc d) (fun d _ => s.flipArc d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [faceDarts, mem_filter] at hd ⊢
    exact ⟨s.flip_mem d hd.1, (s.flip_bottom d hd.1 z).mpr hd.2⟩
  · intro d hd
    simp only [faceDarts, mem_filter] at hd ⊢
    refine ⟨s.flip_mem d hd.1, (s.flip_bottom _ (s.flip_mem d hd.1) z).mp ?_⟩
    rw [s.flip_twice d hd.1]
    exact hd.2
  · intro d hd
    simp only [faceDarts, mem_filter] at hd
    exact s.flip_twice d hd.1
  · intro d hd
    simp only [faceDarts, mem_filter] at hd
    exact s.flip_twice d hd.1

/- Face incidences. We count the corners with a given label directly. -/

lemma member (d : Arc) (f : Region) :
    d ∈ faceDarts s.graph s.label f ↔ d ∈ darts s.graph ∧ s.label d = f := by
  simp only [faceDarts, mem_filter]

set_option maxHeartbeats 2000000 in
lemma bottom_mem (n a : ℕ) (k : ℤ) (p : ℕ) (z : ℤ) :
    ((n,a,k),p) ∈ faceDarts s.graph s.label (0,z) ↔
      n = 0 ∧ 0 ≤ k ∧ k < 2*s.q ∧
      ((a = 0 ∧ ¬s.marked k ∧ ((p = 0 ∧ s.cap k = z) ∨
        (p = 1 ∧ s.cap (s.inc k) = z))) ∨
       (a = 1 ∧ p = 2 ∧ s.cap (s.inc k) = z)) := by
  have hb := s.bounds
  rw [member, arc, valid]
  by_cases ha : a ≤ 1
  · by_cases hp : p < 3
    · have ak : a = 0 ∨ a = 1 := by omega
      rcases ak with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
        by_cases hn : n = 0
      all_goals
        try subst n
      all_goals
        simp only [label, faceAt, Prod.mk.injEq, coord, if_pos rfl, marked, upper]
        grind
    · constructor <;> intro h' <;> omega
  · constructor <;> intro h' <;> omega

lemma bottom_out (z : ℤ) (hz : z < 0 ∨ s.q-3 < z) :
    (faceDarts s.graph s.label (0,z)).card = 0 := by
  have hb := s.bounds
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨n,a,k⟩,p⟩
  rw [bottom_mem]
  unfold cap
  omega

set_option maxHeartbeats 5000000 in
lemma bottom_count (z : ℤ) (hz : 0 ≤ z) (hu : z ≤ s.q-3) :
    (faceDarts s.graph s.label (0,z)).card = 6 := by
  have hb := s.bounds
  by_cases he : z = 0 ∨ z = s.q-3
  · let x : ℤ := if z = 0 then 0 else s.q
    have eq : faceDarts s.graph s.label (0,z) =
        {((0,0,x+3),0), ((0,0,s.dec x),1), ((0,1,s.dec x),2),
         ((0,1,x),2), ((0,1,x+1),2), ((0,1,x+2),2)} := by
      ext d
      rcases d with ⟨⟨n,a,k⟩,p⟩
      constructor
      · rw [bottom_mem]
        rintro ⟨rfl, hk0, hkq, ⟨rfl, hm, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ | ⟨rfl, rfl, hc⟩⟩ <;>
          simp (config := {failIfUnchanged := false}) only
            [mem_insert, mem_singleton, Prod.mk.injEq, dec, x, marked, cap, inc] at * <;>
          grind
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        rintro (h | h | h | h | h | h) <;>
          rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;>
          simp only [bottom_mem, dec, x, marked, cap, inc] <;> grind
    rw [eq]
    simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq, dec, x] <;> omega))
      only [card_insert_of_notMem, card_singleton] <;> omega
  · have eq : faceDarts s.graph s.label (0,z) =
        {((0,0,z+3),0), ((0,0,2*s.q-z),0), ((0,0,z+2),1),
         ((0,0,2*s.q-z-1),1), ((0,1,z+2),2), ((0,1,2*s.q-z-1),2)} := by
      ext d
      rcases d with ⟨⟨n,a,k⟩,p⟩
      constructor
      · rw [bottom_mem]
        rintro ⟨rfl, hk0, hkq, ⟨rfl, hm, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ | ⟨rfl, rfl, hc⟩⟩ <;>
          simp (config := {failIfUnchanged := false}) only
            [mem_insert, mem_singleton, Prod.mk.injEq, marked, cap, inc] at * <;>
          grind
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        rintro (h | h | h | h | h | h) <;>
          rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;>
          simp only [bottom_mem, marked, cap, inc] <;> grind
    rw [eq]
    simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
      only [card_insert_of_notMem, card_singleton] <;> omega

set_option maxHeartbeats 2000000 in
lemma mid_mem {j : ℕ} (hj : 1 ≤ j) (ht : j ≤ s.t)
    (n a : ℕ) (k : ℤ) (p : ℕ) (z : ℤ) :
    ((n,a,k),p) ∈ faceDarts s.graph s.label (j,z) ↔
      s.valid n a k ∧
        ((a = 0 ∧ ((p = 0 ∧ n = j ∧ k = z) ∨
                    (p = 1 ∧ n = j ∧ s.inc k = z) ∨
                    (p = 2 ∧ n+1 = j ∧ k = z))) ∨
         (a = 1 ∧ ((p = 0 ∧ n+1 = j ∧ s.inc k = z) ∨
                    (p = 1 ∧ n+1 = j ∧ k = z) ∨
                    (p = 2 ∧ n = j ∧ s.inc k = z)))) := by
  have fe (m : ℕ) (i : ℤ) : s.faceAt m i = (j,z) ↔ m = j ∧ i = z := by
    simp only [faceAt, Prod.mk.injEq]
    by_cases hm : m = j
    · subst m
      rw [s.interior _ hj ht]
    · constructor <;> intro h <;> omega
  rw [member, arc]
  by_cases hv : s.valid n a k
  · by_cases hp : p < 3
    · rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
        simp (config := {failIfUnchanged := false}) only
          [label, fe, valid, marked, upper] at * <;> grind
    · constructor <;> intro h <;> omega
  · simp [hv]

lemma mid_out {j : ℕ} (hj : 1 ≤ j) (ht : j ≤ s.t) {z : ℤ}
    (hz : z < 0 ∨ 2*s.q ≤ z) : (faceDarts s.graph s.label (j,z)).card = 0 := by
  have hb := s.bounds
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨n,a,k⟩,p⟩
  rw [s.mid_mem hj ht]
  unfold valid inc
  omega

def cutLow (j : ℕ) (z : ℤ) : Prop := j = 1 ∧ s.marked z
def cutHigh (j : ℕ) (z : ℤ) : Prop := j = s.t ∧ s.upper (s.dec z)

set_option maxHeartbeats 3000000 in
lemma mid_list {j : ℕ} (hj : 1 ≤ j) (ht : j ≤ s.t) {z : ℤ}
    (hz : 0 ≤ z) (hu : z < 2*s.q) (d : Arc) :
    d ∈ faceDarts s.graph s.label (j,z) ↔
      d = ((j,0,z),0) ∨ d = ((j,0,s.dec z),1) ∨
      d = ((j-1,1,s.dec z),0) ∨ d = ((j-1,1,z),1) ∨
      (¬s.cutLow j z ∧ d = ((j-1,0,z),2)) ∨
      (¬s.cutHigh j z ∧ d = ((j,1,s.dec z),2)) := by
  rcases d with ⟨⟨n,a,k⟩,p⟩
  have hb := s.bounds
  constructor
  · rw [s.mid_mem hj ht]
    rintro ⟨hv, ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hk⟩ | ⟨rfl, hn, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, hn, hk⟩ | ⟨rfl, hn, rfl⟩ | ⟨rfl, rfl, hk⟩⟩⟩ <;>
      simp (config := {failIfUnchanged := false}) only
        [Prod.mk.injEq, cutLow, cutHigh, valid, upper, marked, dec, inc] at * <;>
      grind
  · simp only [Prod.mk.injEq]
    rintro (h | h | h | h | ⟨hc, h⟩ | ⟨hc, h⟩) <;>
      rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩ <;>
      simp (config := {failIfUnchanged := false}) only
        [s.mid_mem hj ht, cutLow, cutHigh, valid, upper, marked, dec, inc] at * <;>
      grind

set_option maxHeartbeats 2000000 in
lemma mid_count {j : ℕ} (hj : 1 ≤ j) (ht : j ≤ s.t) {z : ℤ}
    (hz : 0 ≤ z) (hu : z < 2*s.q) :
    (faceDarts s.graph s.label (j,z)).card =
      if s.cutLow j z ∨ s.cutHigh j z then 5 else 6 := by
  have hb := s.bounds
  have hm := s.mid_list hj ht hz hu
  by_cases hl : s.cutLow j z
  · have hh : ¬s.cutHigh j z := by
      simp only [cutLow, cutHigh, marked, upper, dec] at hl ⊢
      omega
    have eq : faceDarts s.graph s.label (j,z) =
        {((j,0,z),0), ((j,0,s.dec z),1), ((j-1,1,s.dec z),0),
         ((j-1,1,z),1), ((j,1,s.dec z),2)} := by
      ext d
      simp [hm, hl, hh]
    rw [eq, if_pos (Or.inl hl)]
    simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
      only [card_insert_of_notMem, card_singleton] <;> omega
  by_cases hh : s.cutHigh j z
  · have eq : faceDarts s.graph s.label (j,z) =
        {((j,0,z),0), ((j,0,s.dec z),1), ((j-1,1,s.dec z),0),
         ((j-1,1,z),1), ((j-1,0,z),2)} := by
      ext d
      simp [hm, hl, hh]
    rw [eq, if_pos (Or.inr hh)]
    simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
      only [card_insert_of_notMem, card_singleton] <;> omega
  have eq : faceDarts s.graph s.label (j,z) =
      {((j,0,z),0), ((j,0,s.dec z),1), ((j-1,1,s.dec z),0),
       ((j-1,1,z),1), ((j-1,0,z),2), ((j,1,s.dec z),2)} := by
    ext d
    simp [hm, hl, hh]
  rw [eq, if_neg (not_or.mpr ⟨hl,hh⟩)]
  simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
    only [card_insert_of_notMem, card_singleton] <;> omega

def pent : Finset Region :=
  {(1,0), (1,1), (1,2), (s.t,(s.b : ℤ)+1), (s.t,(s.b : ℤ)+2), (s.t,(s.b : ℤ)+3),
   (1,s.q), (1,s.q+1), (1,s.q+2), (s.t,s.q+s.b+1),
   (s.t,s.q+s.b+2), (s.t,s.q+s.b+3)}

set_option maxHeartbeats 2000000 in
lemma twelve : s.pent.card = 12 := by
  have hb := s.bounds
  unfold pent
  simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
    only [card_insert_of_notMem, card_singleton] <;> omega

set_option maxHeartbeats 2000000 in
lemma pent_spec (j : ℕ) (z : ℤ) :
    (j,z) ∈ s.pent ↔
    1 ≤ j ∧ j ≤ s.t ∧ 0 ≤ z ∧ z < 2*s.q ∧ (s.cutLow j z ∨ s.cutHigh j z) := by
  have hb := s.bounds
  constructor
  · simp only [pent, mem_insert, mem_singleton, Prod.mk.injEq]
    rintro (h | h | h | h | h | h | h | h | h | h | h | h) <;>
      rcases h with ⟨rfl, rfl⟩ <;>
      simp only [cutLow, cutHigh, marked, upper, dec] <;> grind
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [pent, mem_insert, mem_singleton, Prod.mk.injEq]
    simp only [cutLow, cutHigh, marked, upper, dec] at h5
    rcases h5 with ⟨rfl, hm | hm⟩ | ⟨rfl, hu | hu⟩
    · have hz : z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hz with rfl | rfl | rfl <;> simp
    · have hz : z = s.q ∨ z = s.q+1 ∨ z = s.q+2 := by omega
      rcases hz with rfl | rfl | rfl <;> simp
    · have hz : z = (s.b : ℤ)+1 ∨ z = (s.b : ℤ)+2 ∨ z = (s.b : ℤ)+3 := by omega
      rcases hz with rfl | rfl | rfl <;> simp
    · have hz : z = s.q+s.b+1 ∨ z = s.q+s.b+2 ∨ z = s.q+s.b+3 := by omega
      rcases hz with rfl | rfl | rfl <;> simp

lemma five (f) (hf : f ∈ s.pent) : (faceDarts s.graph s.label f).card = 5 := by
  rcases f with ⟨j,z⟩
  obtain ⟨a,b,c,d,e⟩ := (s.pent_spec j z).mp hf
  rw [s.mid_count a b c d, if_pos e]

lemma disk (z : ℤ) : (faceDarts s.graph s.label (0,z)).card = 0 ∨
    (faceDarts s.graph s.label (0,z)).card = 6 := by
  by_cases h : 0 ≤ z ∧ z ≤ s.q-3
  · exact Or.inr (s.bottom_count z h.1 h.2)
  exact Or.inl (s.bottom_out z (by omega))

lemma six (f) (hf : f ∉ s.pent) : (faceDarts s.graph s.label f).card = 0 ∨
    (faceDarts s.graph s.label f).card = 6 := by
  rcases f with ⟨j,z⟩
  by_cases h0 : j = 0
  · subst j
    exact s.disk z
  by_cases hh : j = s.t+1
  · rw [hh, ← s.disk_equal]
    exact s.disk z
  by_cases ho : s.t+1 < j
  · left
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨n,a,k⟩,p⟩ hd
    rw [member, arc] at hd
    have hn := hd.1.1.1
    have hp := hd.1.2
    have he := hd.2
    rcases s.kinds hd.1.1 with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl <;>
      simp only [label, faceAt, Prod.mk.injEq] at he <;> omega
  have hj : 1 ≤ j := by omega
  have ht : j ≤ s.t := by omega
  by_cases hz : 0 ≤ z ∧ z < 2*s.q
  · right
    have hn : ¬(s.cutLow j z ∨ s.cutHigh j z) :=
      fun he => hf ((s.pent_spec j z).mpr ⟨hj,ht,hz.1,hz.2,he⟩)
    rw [s.mid_count hj ht hz.1 hz.2, if_neg hn]
  exact Or.inl (s.mid_out hj ht (z := z) (by omega))

/- Four successive darts suffice to recognize a face orbit. -/

def walk (d : Arc) : Arc := turn (s.reverse d)

lemma walk_mem (d : Arc) (hd : d ∈ darts s.graph) : s.walk d ∈ darts s.graph :=
  turn_mem _ (s.drawing.mem d hd)

lemma walk_label (d : Arc) (hd : d ∈ darts s.graph) : s.label (s.walk d) = s.label d :=
  s.follows d hd

set_option maxHeartbeats 9000000 in
lemma no_short (d : Arc) (hd : d ∈ darts s.graph) :
    s.walk d ≠ d ∧ s.walk (s.walk d) ≠ d ∧ s.walk (s.walk (s.walk d)) ≠ d := by
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hb := s.bounds
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  all_goals
    simp only [walk, reverse]
    split_ifs
  all_goals
    simp (config := {failIfUnchanged := false}) only [tr0, tr1, tr2]
    try split_ifs
  all_goals
    simp (config := {failIfUnchanged := false}) only [tr0, tr1, tr2]
    try split_ifs
  all_goals
    simp only [tr0, tr1, tr2, Ne, Prod.mk.injEq, valid, marked, upper, inc, dec, mir] at *
    try grind

def piece (d : Arc) : Finset Arc :=
  {d, s.walk d, s.walk (s.walk d), s.walk (s.walk (s.walk d))}

lemma piece_size (d : Arc) (hd : d ∈ darts s.graph) : (s.piece d).card = 4 := by
  have h1 := s.walk_mem d hd
  have h2 := s.walk_mem _ h1
  obtain ⟨a,b,c⟩ := s.no_short d hd
  obtain ⟨e,f,_⟩ := s.no_short _ h1
  have g := (s.no_short _ h2).1
  unfold piece
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm e, Ne.symm f, Ne.symm g]

lemma piece_face (d : Arc) (hd : d ∈ darts s.graph) :
    s.piece d ⊆ faceDarts s.graph s.label (s.label d) := by
  have h1 := s.walk_mem d hd
  have h2 := s.walk_mem _ h1
  have h3 := s.walk_mem _ h2
  have a := s.walk_label d hd
  have b := (s.walk_label _ h1).trans a
  have c := (s.walk_label _ h2).trans b
  intro x hx
  rw [s.member]
  simp only [piece, mem_insert, mem_singleton] at hx
  rcases hx with h | h | h | h <;> subst x
  · exact ⟨hd,rfl⟩
  · exact ⟨h1,a⟩
  · exact ⟨h2,b⟩
  · exact ⟨h3,c⟩

lemma piece_reach (d x : Arc) (h : x ∈ s.piece d) : ∃ n : ℕ, s.walk^[n] d = x := by
  simp only [piece, mem_insert, mem_singleton] at h
  rcases h with h | h | h | h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩

lemma orbits : FaceOrbits s.graph s.label s.reverse := by
  intro d hd e he h
  by_contra hn
  have hdj : Disjoint (s.piece d) (s.piece e) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,hm⟩ := s.piece_reach d x hx
    obtain ⟨n,hn'⟩ := s.piece_reach e x hy
    exact hn ⟨m,n,hm.trans hn'.symm⟩
  have u := s.piece_face d hd
  rw [h] at u
  have hcard := card_le_card (union_subset u (s.piece_face e he))
  rw [card_union_of_disjoint hdj, s.piece_size d hd, s.piece_size e he] at hcard
  by_cases hp : s.label e ∈ s.pent
  · have := s.five _ hp
    omega
  · have := s.six _ hp
    omega

lemma fullerene : IsFullerene s.graph := by
  have hb := s.bounds
  refine ⟨s.simple, strong s.drawing s.linked (s.order_bound 4 (by omega)),
    Region, s.label, s.pent, s.reverse, s.twelve, ?_, s.five, s.six, s.orbits,
    euler s.graph s.label s.pent s.twelve s.five s.six⟩
  intro d hd
  exact ⟨s.drawing.mem d hd, s.drawing.inv d hd, rfl, s.follows d hd, s.different d hd⟩

/- A two-coloring and an explicit list of its exceptional edges. -/

def r : ℕ := s.t+s.b

def stripe (j : ℕ) (i : ℤ) : ℤ :=
  if j = 0 then
    if (i < s.q ∧ i ≠ 1) ∨ i = s.q+1 then 1 else 0
  else
    if ((s.b : ℤ)+1 ≤ i ∧ i ≤ s.q+s.b ∧ (j ≠ s.t ∨ i ≠ (s.b : ℤ)+2)) ∨
       (j = s.t ∧ i = s.q+s.b+2) then 1 else 0

def dye (v : Node) : Bool := decide (s.stripe v.1 v.2.2 = (v.2.1 : ℤ))

def upright (j : ℕ) (i : ℤ) : Node × Node := ((j,1,i),(j+1,0,i))
def across (j : ℕ) (i : ℤ) : Node × Node := ((j,1,i),(j,0,i+1))

def exception (o : ℤ) (a : ℕ) : Node × Node :=
  if a = 0 then upright 0 o
  else if a < s.b then upright 0 (o+a+1)
  else if a+1 < s.r then across (a+1-s.b) (o+s.b)
  else upright (s.t-1) (o+s.b+2)

def exceptions (a : Fin (2*s.r)) : Node × Node :=
  if a.val < s.r then s.exception 0 a.val else s.exception s.q (a.val-s.r)

def listed (e : Node × Node) := ∃ a, s.exceptions a = e

lemma in_list {o : ℤ} (ho : o = 0 ∨ o = s.q) {a} (ha : a < s.r) :
    s.listed (s.exception o a) := by
  rcases ho with rfl | rfl
  · refine ⟨⟨a,by omega⟩, ?_⟩
    simp only [exceptions, if_pos ha]
  · refine ⟨⟨s.r+a,by omega⟩, ?_⟩
    simp only [exceptions, if_neg (show ¬s.r+a < s.r by omega), Nat.add_sub_cancel_left]

set_option maxHeartbeats 2000000 in
lemma vertical_bad (j : ℕ) (i : ℤ) (hj : j < s.t) (hi : 0 ≤ i) (hu : i < 2*s.q)
    (hc : s.dye (j,1,i) = s.dye (j+1,0,i)) : s.listed (upright j i) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have form : (j = 0 ∧ (i = 0 ∨ i = s.q ∨
        (2 ≤ i ∧ i ≤ s.b) ∨ (s.q+2 ≤ i ∧ i ≤ s.q+s.b))) ∨
      (j+1 = s.t ∧ (i = (s.b : ℤ)+2 ∨ i = s.q+s.b+2)) := by
    simp only [dye, decide_eq_decide, stripe, Nat.cast_zero, Nat.cast_one] at hc
    omega
  rcases form with ⟨rfl, hi'⟩ | ⟨hj', hi'⟩
  · have firstEdge (o : ℤ) (ho : o = 0 ∨ o = s.q) : s.listed (upright 0 o) := by
      have e := s.in_list ho (a := 0) (by omega)
      simpa only [exception, if_true] using e
    have later (o : ℤ) (ho : o = 0 ∨ o = s.q)
        (h1 : o+2 ≤ i) (h2 : i ≤ o+s.b) : s.listed (upright 0 i) := by
      let a := (i-o-1).toNat
      have ha : o+a+1 = i := by dsimp [a]; omega
      have ha1 : a ≠ 0 := by dsimp [a]; omega
      have ha2 : a < s.b := by dsimp [a]; omega
      have e := s.in_list ho (a := a) (by omega)
      rw [exception, if_neg ha1, if_pos ha2, ha] at e
      exact e
    rcases hi' with e | e | e | e
    · exact firstEdge i (Or.inl e)
    · exact firstEdge i (Or.inr e)
    · exact later 0 (Or.inl rfl) (by omega) (by omega)
    · exact later s.q (Or.inr rfl) e.1 e.2
  · have lastEdge (o : ℤ) (ho : o = 0 ∨ o = s.q) (he : i = o+s.b+2) :
        s.listed (upright j i) := by
      have e := s.in_list ho (a := s.r-1) (by omega)
      rw [exception, if_neg (show s.r-1 ≠ 0 by omega),
        if_neg (show ¬s.r-1 < s.b by omega), if_neg (show ¬s.r-1+1 < s.r by omega),
        show s.t-1 = j by omega, ← he] at e
      exact e
    rcases hi' with e | e
    · exact lastEdge 0 (Or.inl rfl) (by omega)
    · exact lastEdge s.q (Or.inr rfl) e

set_option maxHeartbeats 2000000 in
lemma row_bad (j : ℕ) (i : ℤ) (hd : s.valid j 1 i) (hu : s.valid j 0 (s.inc i))
    (hc : s.dye (j,1,i) = s.dye (j,0,s.inc i)) :
    s.listed ((j,1,i),(j,0,s.inc i)) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have form : 0 < j ∧ j < s.t ∧ (i = s.b ∨ i = s.q+s.b) ∧ s.inc i = i+1 := by
    simp only [dye, decide_eq_decide, stripe, Nat.cast_zero, Nat.cast_one, valid, inc,
      marked, upper] at hd hu hc ⊢
    omega
  obtain ⟨hj,ht,he,hi⟩ := form
  have paid (o : ℤ) (ho : o = 0 ∨ o = s.q) (eq : o+s.b = i) :
      s.listed ((j,1,i),(j,0,s.inc i)) := by
    let a := j+s.b-1
    have h0 : a ≠ 0 := by dsimp [a]; omega
    have h1 : ¬a < s.b := by dsimp [a]; omega
    have h2 : a+1 < s.r := by dsimp [a]; omega
    have e := s.in_list ho (a := a) (by omega)
    rw [exception, if_neg h0, if_neg h1, if_pos h2, show a+1-s.b = j by dsimp [a]; omega, eq] at e
    rw [hi]
    exact e
  rcases he with h | h
  · exact paid 0 (Or.inl rfl) (by omega)
  · exact paid s.q (Or.inr rfl) h.symm

set_option maxHeartbeats 5000000 in
lemma pay (d : Arc) (hd : d ∈ darts s.graph) (hc : s.dye d.1 = s.dye (dest s.graph d)) :
    s.listed (d.1, dest s.graph d) ∨ s.listed (dest s.graph d, d.1) := by
  have hb := s.bounds
  have ht := (s.reverse_data d hd).1
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have hi := hv.2.2.1
  have hu := hv.2.2.2.1
  have hj := hv.1
  rw [dst] at hc ⊢
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  · simp only [reverse] at hc ⊢
    split_ifs at hc ⊢ with hz
    · subst hz
      simp only [valid, marked, upper, dye, decide_eq_decide, stripe, mir,
        Nat.cast_zero] at hv hc
      grind
    · have eq : j-1+1 = j := by omega
      have hc' : s.dye (j-1,1,i) = s.dye (j-1+1,0,i) := by rw [eq]; exact hc.symm
      have e := s.vertical_bad (j-1) i (by omega) hi hu hc'
      unfold upright at e
      rw [eq] at e
      exact Or.inr e
  · simp only [reverse] at hc
    split_ifs at hc <;>
      simp only [valid, marked, upper, dye, decide_eq_decide, stripe, inc,
        Nat.cast_zero, Nat.cast_one] at * <;> omega
  · simp only [reverse] at hc ht ⊢
    split_ifs at hc ht ⊢ with h
    · simp only [valid, marked, upper, dye, decide_eq_decide, stripe, dec,
        Nat.cast_zero, Nat.cast_one] at hv hc h
      omega
    · have eq : s.inc (s.dec i) = i := by unfold inc dec; omega
      have vu : s.valid j 0 (s.inc (s.dec i)) := by rw [eq]; exact hv
      have ce : s.dye (j,1,s.dec i) = s.dye (j,0,s.inc (s.dec i)) := by
        rw [eq]
        exact hc.symm
      have e := s.row_bad j (s.dec i) (s.arc.mp ht).1 vu ce
      rw [eq] at e
      exact Or.inr e
  · simp only [reverse] at hc ⊢
    split_ifs at hc ⊢ with h
    · simp only [valid, marked, upper, dye, decide_eq_decide, stripe, mir,
        Nat.cast_zero, Nat.cast_one] at hv hc
      omega
    · exact Or.inl (s.vertical_bad j i (by omega) hi hu hc)
  · simp only [reverse] at hc
    split_ifs at hc <;>
      simp only [valid, marked, upper, dye, decide_eq_decide, stripe, dec,
        Nat.cast_zero, Nat.cast_one] at * <;> omega
  · simp only [reverse] at hc ht ⊢
    split_ifs at hc ht ⊢ with h
    · simp only [valid, marked, upper, dye, decide_eq_decide, stripe, inc,
        Nat.cast_zero, Nat.cast_one] at hv hc h
      omega
    · exact Or.inl (s.row_bad j i hv (s.arc.mp ht).1 hc)

lemma can : CanDelete s.graph (2*s.r) := by
  refine ⟨s.dye, s.exceptions, ?_⟩
  intro d hd hc
  rcases s.pay d hd hc with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨i,Or.inl hi⟩
  · exact ⟨i,Or.inr hi⟩

/- Dual sublevel sets. Each edge sees at most one of the 2r cuts. -/

def Close (x y : ℤ) : Prop := x ≤ y+1 ∧ y ≤ x+1

lemma Close.sym {x y} (a : Close x y) : Close y x := ⟨a.2,a.1⟩

lemma Close.max2 {x y u v} (a : Close x y) (b : Close u v) : Close (max x u) (max y v) := by
  unfold Close at *
  omega

lemma Close.min2 {x y u v} (a : Close x y) (b : Close u v) : Close (min x u) (min y v) := by
  unfold Close at *
  omega

def offset (o i : ℤ) : ℤ := if i-o < s.q then i-o else i-o-2*s.q
def diskPos (o i : ℤ) : ℤ := if o = 0 then i else s.q-3-i

def base (d : ℤ) : ℤ :=
  max 0 (min (s.b : ℤ) (min (d+1) (s.r+s.b-d : ℤ)))

def roof (d : ℤ) : ℤ := max 0 ((s.r : ℤ)-1-d)

def body (j : ℕ) (z : ℤ) : ℤ :=
  max (max 0 (if j = 1 ∧ z = 1 then 1 else 0))
    (max (min ((s.b : ℤ)-j) (min (-z) (s.r+s.b+z : ℤ)))
      (max (min ((j : ℤ)+s.b-1) (min ((s.r : ℤ)+s.b-z) ((j : ℤ)+z-2)))
        (min ((j : ℤ)+s.b) (min ((s.r : ℤ)+s.b+3-z) ((j : ℤ)+z-3)))))

def level (o : ℤ) (f : Region) : ℤ :=
  if f.1 = 0 then s.base (s.diskPos o f.2)
  else if f.1 = s.t+1 then s.roof (s.diskPos o f.2)
  else s.body f.1 (s.offset o f.2)

lemma middle_level (o : ℤ) (j : ℕ) (hj : 1 ≤ j) (ht : j ≤ s.t) (i : ℤ) :
    s.level o (s.faceAt j i) = s.body j (s.offset o i) := by
  simp only [faceAt, level, s.interior j hj ht, if_neg (show j ≠ 0 by omega),
    if_neg (show j ≠ s.t+1 by omega)]

lemma low_level (o i : ℤ) :
    s.level o (s.faceAt 0 i) = s.base (s.diskPos o (s.cap i)) := by
  simp only [faceAt, level, coord, if_true]

lemma high_level (o i : ℤ) :
    s.level o (s.faceAt (s.t+1) i) =
      s.roof (s.diskPos o (s.cap (s.mir (s.b+3 : ℤ) i))) := by
  simp only [faceAt, level, coord, if_neg (show s.t+1 ≠ 0 by omega), if_true]

set_option maxHeartbeats 2000000 in
lemma body_step {j n : ℕ} {z w : ℤ}
    (h : (n = j ∧ w = z+1) ∨ (n = j+1 ∧ (z = w ∨ z = w+1))) :
    Close (s.body j z) (s.body n w) := by
  unfold body
  repeat' first | apply Close.max2 | apply Close.min2
  all_goals unfold Close <;> omega

lemma base_step {d e : ℤ} (h : Close d e) : Close (s.base d) (s.base e) := by
  unfold base
  repeat' first | apply Close.max2 | apply Close.min2
  all_goals unfold Close at * <;> omega

lemma roof_step {d e : ℤ} (h : Close d e) : Close (s.roof d) (s.roof e) := by
  unfold roof
  apply Close.max2 <;> unfold Close at * <;> omega

set_option maxHeartbeats 5000000 in
lemma base_join {d z : ℤ} (hd : 0 ≤ d)
    (hz : z = -d ∨ z = -d-1 ∨ z = d+2 ∨ z = d+3 ∨ (d = 0 ∧ z = 1)) :
    Close (s.base d) (s.body 1 z) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  rcases hz with hz | hz | hz | hz | ⟨he,hz⟩ <;>
    subst z <;> unfold Close base body <;> omega

set_option maxHeartbeats 5000000 in
lemma roof_join {d z : ℤ} (hd : 0 ≤ d)
    (hz : z = (s.b : ℤ)-d ∨ z = (s.b : ℤ)+1-d ∨ z = (s.b : ℤ)+3+d ∨
       z = (s.b : ℤ)+4+d ∨ (d = 0 ∧ z = (s.b : ℤ)+2)) :
    Close (s.body s.t z) (s.roof d) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  rcases hz with hz | hz | hz | hz | ⟨he,hz⟩ <;>
    subst z <;> unfold Close roof body <;> omega

def far (o i : ℤ) : Prop :=
  s.offset o i ≤ -(s.r : ℤ)-6 ∨ (s.r : ℤ)+6 ≤ s.offset o i

set_option maxHeartbeats 5000000 in
lemma vanish {o i : ℤ} (ho : o = 0 ∨ o = s.q) (hi : 0 ≤ i) (hu : i < 2*s.q)
    (j : ℕ) (hj : j ≤ s.t+1) (hf : s.far o i) : s.level o (s.faceAt j i) = 0 := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have h1 : (s.r : ℤ)+s.b ≤ s.diskPos o (s.cap i) := by
    simp only [far, diskPos, cap, offset] at hf ⊢
    omega
  have h2 : (s.r : ℤ)-1 ≤ s.diskPos o (s.cap (s.mir (s.b+3 : ℤ) i)) := by
    simp only [far, diskPos, cap, offset, mir] at hf ⊢
    omega
  have hv : s.body j (s.offset o i) = 0 := by
    unfold far at hf
    unfold body
    omega
  by_cases h : j = 0
  · subst j
    rw [low_level, base]
    omega
  by_cases k : j = s.t+1
  · subst j
    rw [high_level, roof]
    omega
  simpa only [level, faceAt, coord, if_neg h, if_neg k] using hv

def rowStep (j : ℕ) (i : ℤ) (n : ℕ) (k : ℤ) : Prop :=
  (n = j ∧ k = s.inc i) ∨ (n = j+1 ∧ (i = k ∨ i = s.inc k))

set_option maxHeartbeats 5000000 in
lemma disk_step {i k o : ℤ} (hi : 0 ≤ i) (hu : i < 2*s.q)
    (hk : k = s.inc i) :
    Close (s.diskPos o (s.cap i)) (s.diskPos o (s.cap k)) ∧
    Close (s.diskPos o (s.cap (s.mir (s.b+3 : ℤ) i)))
      (s.diskPos o (s.cap (s.mir (s.b+3 : ℤ) k))) := by
  have hb := s.bounds
  subst k
  simp only [Close, diskPos, cap, mir, inc]
  omega

set_option maxHeartbeats 5000000 in
lemma join_low {i k o : ℤ} (ho : o = 0 ∨ o = s.q)
    (hi : 0 ≤ i) (hu : i < 2*s.q) (hk : 0 ≤ k) (hk' : k < 2*s.q)
    (e : i = k ∨ i = s.inc k)
    (near : ¬s.far o i ∨ ¬s.far o k) :
    Close (s.level o (s.faceAt 0 i)) (s.level o (s.faceAt 1 k)) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  rw [s.low_level, s.middle_level o 1 le_rfl s.tall]
  apply s.base_join
  · simp only [diskPos, cap]
    omega
  · simp only [far, diskPos, cap, offset, inc] at e near ⊢
    omega

set_option maxHeartbeats 5000000 in
lemma join_high {i k o : ℤ} (ho : o = 0 ∨ o = s.q)
    (hi : 0 ≤ i) (hu : i < 2*s.q) (hk : 0 ≤ k) (hk' : k < 2*s.q)
    (e : i = k ∨ i = s.inc k)
    (near : ¬s.far o i ∨ ¬s.far o k) :
    Close (s.level o (s.faceAt s.t i)) (s.level o (s.faceAt (s.t+1) k)) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  rw [s.middle_level o s.t s.tall le_rfl, s.high_level]
  apply s.roof_join
  · simp only [diskPos, cap, mir]
    omega
  · simp only [far, diskPos, cap, offset, inc, mir] at e near ⊢
    omega

set_option maxHeartbeats 2000000 in
lemma close_step {j n : ℕ} {i k o : ℤ} (ho : o = 0 ∨ o = s.q)
    (hi : 0 ≤ i) (hu : i < 2*s.q) (hk : 0 ≤ k) (hk' : k < 2*s.q)
    (hn : n ≤ s.t+1) (e : s.rowStep j i n k) :
    Close (s.level o (s.faceAt j i)) (s.level o (s.faceAt n k)) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have hj : j ≤ s.t+1 := by unfold rowStep at e; omega
  by_cases near : ¬s.far o i ∨ ¬s.far o k
  · have he : (n = j ∧ s.offset o k = s.offset o i+1) ∨
        (n = j+1 ∧ (s.offset o i = s.offset o k ∨ s.offset o i = s.offset o k+1)) := by
      simp only [rowStep, far, offset, inc] at e near ⊢
      omega
    by_cases eq : n = j
    · subst n
      have hi' : k = s.inc i := by unfold rowStep at e; omega
      by_cases bot : j = 0
      · subst j
        rw [low_level, low_level]
        exact s.base_step (s.disk_step (o := o) hi hu hi').1
      by_cases top : j = s.t+1
      · subst j
        rw [high_level, high_level]
        exact s.roof_step (s.disk_step (o := o) hi hu hi').2
      rw [s.middle_level o j (by omega) (by omega), s.middle_level o j (by omega) (by omega)]
      exact s.body_step he
    · have hs : n = j+1 ∧ (i = k ∨ i = s.inc k) := by unfold rowStep at e; omega
      by_cases bot : j = 0
      · subst j
        rw [hs.1]
        exact s.join_low ho hi hu hk hk' hs.2 near
      by_cases top : n = s.t+1
      · rw [show j = s.t by omega, top]
        exact s.join_high ho hi hu hk hk' hs.2 near
      rw [s.middle_level o j (by omega) (by omega), s.middle_level o n (by omega) (by omega)]
      exact s.body_step he
  · rw [s.vanish ho hi hu j hj (by by_contra h; exact near (Or.inl h)),
        s.vanish ho hk hk' n hn (by by_contra h; exact near (Or.inr h))]
    unfold Close
    omega

def Compatible (u v : Region) : Prop :=
  Close (s.level 0 u) (s.level 0 v) ∧ Close (s.level s.q u) (s.level s.q v) ∧
  (s.level 0 u = s.level 0 v ∨ s.level s.q u = s.level s.q v)

lemma compatible_sym {u v} (h : s.Compatible u v) : s.Compatible v u :=
  ⟨h.1.sym,h.2.1.sym,h.2.2.imp Eq.symm Eq.symm⟩

set_option maxHeartbeats 2000000 in
lemma compatible_step {j n : ℕ} {i k : ℤ}
    (hi : 0 ≤ i) (hu : i < 2*s.q) (hk : 0 ≤ k) (hk' : k < 2*s.q)
    (hn : n ≤ s.t+1) (e : s.rowStep j i n k) :
    s.Compatible (s.faceAt j i) (s.faceAt n k) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  refine ⟨s.close_step (Or.inl rfl) hi hu hk hk' hn e,
    s.close_step (Or.inr rfl) hi hu hk hk' hn e, ?_⟩
  have hj : j ≤ s.t+1 := by unfold rowStep at e; omega
  have dis : (s.far 0 i ∧ s.far 0 k) ∨ (s.far s.q i ∧ s.far s.q k) := by
    simp only [rowStep, far, offset, inc] at e ⊢
    omega
  rcases dis with ⟨u,v⟩ | ⟨u,v⟩
  · left
    rw [s.vanish (Or.inl rfl) hi hu j hj u, s.vanish (Or.inl rfl) hk hk' n hn v]
  · right
    rw [s.vanish (Or.inr rfl) hi hu j hj u, s.vanish (Or.inr rfl) hk hk' n hn v]

lemma compat (d : Arc) (hd : d ∈ darts s.graph) :
    s.Compatible (s.label d) (s.label (s.reverse d)) := by
  rw [s.drawing.right _ hd]
  rcases d with ⟨⟨j,a,i⟩,p⟩
  obtain ⟨hv,hp⟩ := s.arc.mp hd
  have h := hv.1
  have hi := hv.2.2.1
  have hu := hv.2.2.2.1
  have hb := s.bounds
  have hk : 0 ≤ s.inc i := by unfold inc; omega
  have hk' : s.inc i < 2*s.q := by unfold inc; omega
  have lo : s.Compatible (s.faceAt j i) (s.faceAt j (s.inc i)) :=
    s.compatible_step (j := j) (n := j) hi hu hk hk' (by omega) (Or.inl ⟨rfl,rfl⟩)
  have up' : s.Compatible (s.faceAt (j+1) i) (s.faceAt (j+1) (s.inc i)) :=
    s.compatible_step (j := j+1) (n := j+1) hi hu hk hk' (by omega) (Or.inl ⟨rfl,rfl⟩)
  have diag : s.Compatible (s.faceAt j (s.inc i)) (s.faceAt (j+1) i) :=
    s.compatible_step (j := j) (n := j+1) hk hk' hi hu (by omega) (Or.inr ⟨rfl,Or.inr rfl⟩)
  have v0 : s.Compatible (s.faceAt j i) (s.faceAt (j+1) i) :=
    s.compatible_step (j := j) (n := j+1) hi hu hi hu (by omega) (Or.inr ⟨rfl,Or.inl rfl⟩)
  have v1 : s.Compatible (s.faceAt j (s.inc i)) (s.faceAt (j+1) (s.inc i)) :=
    s.compatible_step (j := j) (n := j+1) hk hk' hk hk' (by omega) (Or.inr ⟨rfl,Or.inl rfl⟩)
  rcases s.kinds hv with rfl | rfl <;> rcases ports hp with rfl | rfl | rfl
  · exact lo
  · exact diag
  · simp only [tr2, label]; exact s.compatible_sym v0
  · exact s.compatible_sym up'
  · exact s.compatible_sym diag
  · simp only [tr2, label]; exact v1

def below (x t : ℤ) : Bit := if x ≤ t then 1 else 0

def mask (a : Fin (2*s.r)) (f : Region) : Bit :=
  if a.val < s.r then below (s.level 0 f) a.val
  else below (s.level s.q f) (a.val-s.r : ℕ)

lemma below_ne {x y t : ℤ} (h : below x t ≠ below y t) :
    (x ≤ t ∧ t < y) ∨ (y ≤ t ∧ t < x) := by
  unfold below at h
  split_ifs at h <;> first | contradiction | omega

lemma one_level {x y a b : ℤ} (h : Close x y)
    (u : below x a ≠ below y a) (v : below x b ≠ below y b) : a = b := by
  have := below_ne u
  have := below_ne v
  unfold Close at h
  omega

lemma separated (d : Arc) (hd : d ∈ darts s.graph) (a b : Fin (2*s.r))
    (ha : s.mask a (s.label d) ≠ s.mask a (s.label (s.reverse d)))
    (hb : s.mask b (s.label d) ≠ s.mask b (s.label (s.reverse d))) : a = b := by
  obtain ⟨h0,h1,dis⟩ := s.compat d hd
  apply Fin.ext
  unfold mask at ha hb
  by_cases h : a.val < s.r <;> by_cases k : b.val < s.r
  · simp only [if_pos h] at ha
    simp only [if_pos k] at hb
    have := one_level h0 ha hb
    omega
  · simp only [if_pos h] at ha
    simp only [if_neg k] at hb
    rcases dis with e | e
    · exact (ha (congrArg (fun z => below z a.val) e)).elim
    · exact (hb (congrArg (fun z => below z (b.val-s.r : ℕ)) e)).elim
  · simp only [if_neg h] at ha
    simp only [if_pos k] at hb
    rcases dis with e | e
    · exact (hb (congrArg (fun z => below z b.val) e)).elim
    · exact (ha (congrArg (fun z => below z (a.val-s.r : ℕ)) e)).elim
  · simp only [if_neg h] at ha
    simp only [if_neg k] at hb
    have := one_level h1 ha hb
    omega

set_option maxHeartbeats 5000000 in
lemma six_values {o : ℤ} (ho : o = 0 ∨ o = s.q) :
    s.level o (1,o) = 0 ∧ s.level o (1,o+1) = 1 ∧ s.level o (1,o+2) = 1 ∧
    s.level o (s.t,o+s.b+1) = (s.r : ℤ)-1 ∧
    s.level o (s.t,o+s.b+2) = (s.r : ℤ)-1 ∧
    s.level o (s.t,o+s.b+3) = (s.r : ℤ) := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have ev (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ s.t) (i : ℤ) (hi : i < s.q) :
      s.level o (j,o+i) = s.body j i := by
    have e : s.offset o (o+i) = i := by unfold offset; omega
    simp only [level, if_neg (show j ≠ 0 by omega), if_neg (show j ≠ s.t+1 by omega), e]
  have a : s.level o (1,o) = 0 := by
    have e := ev 1 le_rfl s.tall 0 (by omega)
    rw [add_zero] at e
    rw [e, body]
    omega
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ev 1 le_rfl s.tall 1 (by omega),body]
    omega
  · rw [ev 1 le_rfl s.tall 2 (by omega),body]
    omega
  · rw [add_assoc, ev s.t s.tall le_rfl ((s.b : ℤ)+1) (by omega), body]
    omega
  · rw [add_assoc, ev s.t s.tall le_rfl ((s.b : ℤ)+2) (by omega), body]
    omega
  · rw [add_assoc, ev s.t s.tall le_rfl ((s.b : ℤ)+3) (by omega), body]
    omega

lemma other_values {o c : ℤ} (ho : o = 0 ∨ o = s.q) (hc : c = 0 ∨ c = s.q)
    (hn : o ≠ c) :
    s.level o (1,c) = 0 ∧ s.level o (1,c+1) = 0 ∧ s.level o (1,c+2) = 0 ∧
    s.level o (s.t,c+s.b+1) = 0 ∧ s.level o (s.t,c+s.b+2) = 0 ∧
    s.level o (s.t,c+s.b+3) = 0 := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  have zero (j : ℕ) (hj : 1 ≤ j) (ht : j ≤ s.t) (i : ℤ) (hi : c ≤ i) (hu : i ≤ c+6) :
      s.level o (j,i) = 0 := by
    have h := s.vanish ho (i := i) (by omega) (by omega) j (by omega)
      (by unfold far offset; omega)
    simpa only [faceAt, s.interior j hj ht] using h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply zero <;> omega

set_option maxHeartbeats 2000000 in
lemma pent_sum (m : Region → Bit) :
    ∑ f ∈ s.pent, m f =
      m (1,0) + (m (1,1) + (m (1,2) + (m (s.t,(s.b : ℤ)+1) +
      (m (s.t,(s.b : ℤ)+2) + (m (s.t,(s.b : ℤ)+3) + (m (1,s.q) + (m (1,s.q+1) +
      (m (1,s.q+2) + (m (s.t,s.q+s.b+1) + (m (s.t,s.q+s.b+2) +
      m (s.t,s.q+s.b+3))))))))))) := by
  have hb := s.bounds
  unfold pent
  simp (disch := (simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega))
    only [sum_insert, sum_singleton]

set_option maxHeartbeats 2000000 in
lemma odd (a : Fin (2*s.r)) : ∑ d ∈ darts s.graph, s.mask a (s.label d) = 1 := by
  have hb := s.bounds
  have hr : s.r = s.t+s.b := rfl
  rw [count_labels s.graph s.label s.pent s.five s.six, s.pent_sum]
  by_cases h : a.val < s.r
  · obtain ⟨a0,a1,a2,a3,a4,a5⟩ := s.six_values (o := 0) (Or.inl rfl)
    obtain ⟨b0,b1,b2,b3,b4,b5⟩ :=
      s.other_values (o := 0) (c := s.q) (Or.inl rfl) (Or.inr rfl) (by omega)
    simp only [zero_add] at a1 a2 a3 a4 a5
    simp only [mask, if_pos h, a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5,below,
      if_pos (show (0 : ℤ) ≤ a.val by omega), if_neg (show ¬(s.r : ℤ) ≤ a.val by omega)]
    split_ifs <;> decide
  · obtain ⟨b0,b1,b2,b3,b4,b5⟩ := s.six_values (o := s.q) (Or.inr rfl)
    obtain ⟨a0,a1,a2,a3,a4,a5⟩ :=
      s.other_values (o := s.q) (c := 0) (Or.inr rfl) (Or.inl rfl) (by omega)
    simp only [zero_add] at a1 a2 a3 a4 a5
    have ha := a.isLt
    simp only [mask, if_neg h, a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5,below,
      if_pos (show (0 : ℤ) ≤ ((a.val-s.r : ℕ) : ℤ) by omega),
      if_neg (show ¬(s.r : ℤ) ≤ ((a.val-s.r : ℕ) : ℤ) by omega)]
    split_ifs <;> decide

lemma frustration : bipartiteFrustration s.graph = 2*s.r := by
  unfold bipartiteFrustration
  refine IsLeast.csInf_eq ⟨s.can, ?_⟩
  intro n hn
  exact pack s.drawing s.mask s.odd s.separated hn

/- The integral vector. Its entries are the values 1 and -2.
Each neighbor contributes 1 minus three times a zero-one indicator. -/

def mass (v : Node) : ℤ :=
  if (v.2.2 + 2*((v.1 : ℤ)+v.2.1) : ℤ) % 3 = 1 then -2 else 1

def vector (v : Node) : ℚ := mass v

lemma full (v : Node) : vector v ≠ 0 := by
  unfold vector mass
  split_ifs <;> norm_num

lemma root_value : vector (0,1,0) = 1 := by
  norm_num [vector, mass]

set_option maxHeartbeats 5000000 in
lemma sum_mass (v : Node) (hv : v ∈ s.graph.vertices) :
    mass (s.graph.nb v 0) + mass (s.graph.nb v 1) + mass (s.graph.nb v 2) = 0 := by
  have hb := s.bounds
  have hq := s.phase
  have ht := s.align
  rcases v with ⟨j,a,i⟩
  rw [vertex] at hv
  rcases s.kinds hv with rfl | rfl <;> simp only [nbr, reverse] <;> split_ifs <;>
    simp only [mass, valid, marked, upper, inc, dec, mir] at * <;> omega

lemma zero_vec : InKernel s.graph vector := by
  intro v hv
  unfold vector
  exact_mod_cast s.sum_mass v hv

end
end Strip

abbrev K := ZMod 13

def Kernel {V A : Type} [Add A] [Zero A] (G : CubicMap V) (x : V → A) :=
  ∀ v ∈ G.vertices, x (G.nb v 0) + x (G.nb v 1) + x (G.nb v 2) = 0

/- A compact certificate for the strip of half-width six.
A row is written as an integer with 12 base-13 digits, least significant
digit first. The numbers below are checked inside the kernel. -/

namespace Seed

open Matrix

abbrev I := Fin 12
abbrev Z := Fin 13
abbrev Row := I → K

def prev (i : I) : I := ⟨(i.val+11)%12, Nat.mod_lt _ (by decide)⟩
def reflCol (c : ℕ) (i : I) : I := ⟨(12+c-i.val)%12, Nat.mod_lt _ (by decide)⟩

def atOne (x : Row) (i : I) : K :=
  if i.val%6 < 3 then 0 else -x i - x (prev i)

def atTwo (x : Row) (i : I) : K :=
  -(if i.val%6 < 3 then x (reflCol 1 i) else atOne x i)
   - (if (prev i).val%6 < 3 then x (reflCol 3 i) else atOne x (prev i))

def advance (z : Z) : Z := ⟨if z.val < 12 then z.val+1 else 1, by split <;> omega⟩

def height : ℕ → Z
  | 0 => 0
  | n+1 => advance (height n)

def gap (z : Z) : ℕ := (z.val+1)%3+1

lemma height_phase (n : ℕ) : (height n).val % 3 = n%3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [height]
    simp only [advance]
    have hz := (height n).isLt
    change (height n).val < 13 at hz
    split <;> omega

def index (z : Z) (i : I) : I :=
  ⟨(i.val+12-gap z)%12, Nat.mod_lt _ (by decide)⟩

def move (b : ℕ) (i : I) : I := ⟨(i.val+b)%12, Nat.mod_lt _ (by decide)⟩

lemma index_move : ∀ (z : Z) (i : I), move (gap z) (index z i) = i := by
  decide +kernel

def digit (a : ℕ) (i : I) : K := ((a / 13^i.val) % 13 : ℕ)

def stageCode (z : Z) (i : I) : ℕ :=
  match z.val with
  | 0 => ![1930018886042, 2040, 21505924728600, 2378, 33124, 430612,
      753382058, 9846690360, 757437720, 11478151802, 159883221316, 2078481877108] i
  | 1 => ![21219603245386, 23160226630815, 1792160394220, 1792160422443, 366562, 4765124,
      67144714, 888104295, 883677340, 137110707747, 1769324760658, 23000343409316] i
  | 2 => ![6246865861574, 5938519651063, 137858493862, 19713764336758, 21505924766467, 499238,
      754276406, 10538154367, 9716395078, 11351912182, 183534214123, 2409726471542] i
  | 3 => ![16582178923310, 13053322997651, 19151725868200, 5238622717020, 5376481544152, 1792165085831,
      66183950, 1011507419, 2716634440, 129156840540, 1747503871048, 22646393876639] i
  | 4 => ![9319708635861, 18911958959529, 16469603258598, 2629915848124, 14475141686140, 16129444095030,
      21506679641469, 10415345121, 7764920982, 17473593436, 202704842860, 2648458959510] i
  | 5 => ![13282912024005, 20316676591316, 13155294165369, 6139189434168, 8123046876336, 17783750087040,
      8960867470605, 1793298903284, 4795746801, 134775432792, 1721328654864, 22389248940240] i
  | 6 => ![12866336901015, 14948755571216, 15076310681504, 5954892189243, 11114331119879, 1113473039363,
      21644538868095, 12555411785264, 21512299239776, 20442769827, 223261526111, 2921175383867] i
  | 7 => ![9452079928928, 20723405395408, 18524098493726, 4219056224080, 8169548349368, 13010909577540,
      2470913060672, 14200688750992, 12551435235374, 1925357062480, 1697802797432, 22095155305860] i
  | 8 => ![16990442132261, 18362192385458, 9290993978505, 2507104377021, 12861592170506, 4068923429057,
      9895570147949, 10360155625202, 21648515417985, 8981306774229, 21754290850154, 3238794508793] i
  | 9 => ![6802515997564, 13185043192244, 20884495803726, 13442314420234, 9882383476110, 8319743892908,
      11412957502156, 6776847394436, 16540494100734, 17918522394346, 17812684215870, 384365351132] i
  | 10 => ![18190569387734, 7044193791542, 14605996863110, 16003032737451, 2064178270479, 8840292860222,
      5644749341366, 8841948084758, 2060929798790, 16019352175299, 14747094144471, 8834703416558] i
  | 11 => ![21513220265099, 5707516164, 3589464312095, 17928647766501, 7172386436950, 14345725955985,
      10755370572131, 10753773269316, 14347381580375, 7297173560589, 19711854403990, 3449955051225] i
  | _ => ![139378565692, 1802128127810, 19715284408250, 1802128128148, 21507444835424, 1802128558592,
      21507377626828, 1801307570450, 21507381682490, 1802939031892, 21667328023616, 3880610005088] i

def pinCode (z : Z) (i : I) : ℕ :=
  match z.val with
  | 0 => ![19871272055740, 3457936731185, 4471802766533, 907121921681, 16423249992293, 8805742181910,
      20757184949957, 17309104593509, 7919071849973, 19861425367577, 916968611885, 7150629006558] i
  | 1 => ![19871272055740, 19448435291767, 2611368997326, 20029744555380, 14129255430044, 12142322542166,
      12277895941962, 14356661985498, 8817986402119, 6787989792611, 9032566455199, 18759528408697] i
  | 2 => ![19871272055740, 5085946298369, 11052547933282, 10612591685827, 7211542357371, 21249339950941,
      22097530715105, 17160114614189, 21600559511568, 6016163270872, 8705513631088, 12741194117663] i
  | 3 => ![19871272055740, 1793147570956, 13230343424413, 15647940766173, 4520337690558, 11664545629930,
      20361304666951, 16796457547338, 21196057557530, 21295980298750, 1837073818542, 17247514564005] i
  | 4 => ![19871272055740, 17409786799146, 8954853973674, 8289626886802, 2480427117598, 15209802990354,
      19936748260157, 2548175317325, 7271905493539, 17447788216379, 14073615094137, 15111275495119] i
  | 5 => ![19871272055740, 5301416803255, 331074049772, 2987850292272, 20495140863133, 19262128600401,
      19232826972113, 13952691231402, 9192517881415, 17810185323048, 7896031961689, 1557139585077] i
  | 6 => ![19871272055740, 15468385460178, 22393465498675, 21728264585561, 6160381476653, 6524281268646,
      21533647284787, 6085727154066, 7129235298729, 1004955998489, 19265561548624, 581198670115] i
  | 7 => ![19871272055740, 10587836335987, 9392243982327, 4716610778556, 5481762746864, 10124427636633,
      23115884444563, 10883544261760, 713359867322, 3827317694773, 7033771557775, 4219399774965] i
  | 8 => ![19871272055740, 16359937121334, 18543484693836, 14897948752714, 13797125116594, 2193974942638,
      19942654851042, 1810959916780, 10609638940379, 13461986984928, 8495968655266, 19229784737447] i
  | 9 => ![19871272055740, 7910306867945, 564930476576, 2992484460902, 5977061662807, 821767911976,
      16436255391401, 8685025298405, 22728560392991, 10361760636254, 23031310607254, 15072421524626] i
  | 10 => ![19871272055740, 5943839730401, 17017277473454, 2461854961970, 6531088848987, 5837239955714,
      21246849244349, 13521521227397, 10952157576254, 20513093598674, 4321534006947, 10245620014537] i
  | 11 => ![19871272055740, 9946274316928, 22042861102702, 1666668529930, 11591220148054, 15419251061108,
      9946207110880, 21527070978687, 12116298763918, 13236865523350, 9809798691863, 2056706140292] i
  | _ => ![19871272055740, 3457936731185, 2769999513110, 15856896445482, 3255847465170, 10368870812740,
      20757184949957, 17309104593509, 6217268967843, 11650968462667, 9128241618978, 8713757637388] i

def plusCode (z : Z) (i : I) : ℕ :=
  match z.val with
  | 0 => ![18834874271964, 20934710072821, 16279778098613, 11816499275100, 13338155536776, 15978189485720,
      20664205543116, 21246961109149, 17308819776557, 12755458235340, 12261275364744, 17632433123480] i
  | 1 => ![16784258549287, 16076068643198, 937913861950, 2596062263695, 9111287513068, 1536762989154,
      2125710853663, 23060546701742, 10255680561310, 8000518511095, 572895847852, 17085620247186] i
  | 2 => ![3120060323124, 16788229443949, 8911075280555, 17967994470931, 10541062814576, 17987539981270,
      6428856514356, 17849832768661, 18937972477235, 334318167499, 10581636962624, 8832871124230] i
  | 3 => ![11232835638777, 6001406000495, 18888841136471, 5774422910120, 6795568114808, 16661394933801,
      7613777056113, 12954978007415, 12521755262399, 1384392766040, 1254431145272, 15677503217889] i
  | 4 => ![833051849900, 7003881063308, 8646550215701, 11105883019812, 6368216351700, 8519227508177,
      12251445390860, 12609436612412, 11933176877789, 17804874692388, 21778669717140, 6431956444313] i
  | 5 => ![12980219144613, 17654896063059, 11237813807264, 4758014438803, 21332486554137, 23021659767134,
      14462498093757, 11008955837211, 15956472347216, 9400114977067, 17152021932993, 5643867036206] i
  | 6 => ![14619609225703, 18910528371211, 6366775854099, 5672183835247, 19875723003571, 7521785074647,
      5735159560927, 14365128104419, 11601251230971, 12936708467143, 22911838330459, 21713117063103] i
  | 7 => ![16725981531692, 4978947007105, 19196085473969, 19232701390232, 18803998623812, 3549537516015,
      11172458972828, 8756962030825, 5944803304361, 4705225665848, 4360268018228, 17088854626215] i
  | 8 => ![22950089256918, 15158811808926, 7389717438143, 13205359872067, 6803950751095, 20692722301043,
      12467217988902, 4527651345534, 15363667002647, 9869586650923, 17162932338175, 18691783525067] i
  | 9 => ![16379158060565, 18987698430086, 10560469940927, 11576997863147, 20323174143623, 14053816318022,
      21129002607005, 9714898274054, 3473494614503, 12870423122483, 5014677443567, 9676200724118] i
  | 10 => ![10875711523736, 4205656538865, 3583387651993, 3003773253614, 7954716943671, 5015883461125,
      16443222172184, 22986549260505, 15758880508177, 8421932808926, 2707933206399, 17018296636045] i
  | 11 => ![11420696020433, 13529281427831, 12018501577085, 16831905100227, 22690887589756, 21946281270190,
      12321730750217, 6155757817679, 14422324363205, 7528363004043, 2698422618844, 9315103951150] i
  | _ => ![921597690527, 15560501204328, 16279778098613, 11816499275100, 13338155536776, 15978189485720,
      2740324464503, 15872689492152, 17308819776557, 12755458235340, 12261275364744, 17632433123480] i

def stage (z : Z) : Matrix I I K := Matrix.of fun i j => digit (stageCode z i) j

def shifted (z : Z) : Matrix I I K := Matrix.of fun i j => stage z (index z i) j

def spike : Matrix I I K :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

def test (z : Z) (b : Bool) : Matrix I I K :=
  if b then shifted z + 1 else shifted z - 1 + spike

def witness (z : Z) (b : Bool) : Matrix I I K :=
  Matrix.of fun i j => digit (if b then plusCode z i else pinCode z i) j

def unitRow (i : I) : Row := fun j => if j = i then 1 else 0

set_option maxHeartbeats 3000000 in
lemma start_ok : ∀ i j : I, stage 0 i j = atTwo (unitRow j) i := by
  intro i j
  dsimp only [stage, Matrix.of_apply]
  revert i j
  decide +kernel

set_option maxHeartbeats 5000000 in
lemma step_ok : ∀ (z : Z) (i j : I),
    stage (advance z) i j = -stage z i j - stage z (prev i) j := by
  intro z i j
  dsimp only [stage, Matrix.of_apply]
  revert z i j
  decide +kernel

/- The two checks are for K+I and for K-I with its (0,0) entry incremented.
The latter is used only on input vectors with zeroth entry zero. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
lemma inverse_ok (z : Z) : ∀ (b : Bool) (i j : I),
    Matrix.dotProductᵣ (fun k => witness z b i k) (fun k => test z b k j) =
      if i = j then 1 else 0 := by
  fin_cases z <;> decide +kernel

lemma inverse (z : Z) (b : Bool) : witness z b * test z b = 1 := by
  apply Matrix.ext
  intro i j
  have he := inverse_ok z b i j
  rw [Matrix.dotProductᵣ_eq] at he
  rw [Matrix.one_apply]
  exact he

lemma inject (z : Z) (b : Bool) (x : Row) (hz : test z b *ᵥ x = 0) : x = 0 := by
  have h := congrArg (fun y => witness z b *ᵥ y) hz
  change witness z b *ᵥ test z b *ᵥ x = witness z b *ᵥ 0 at h
  rwa [Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec, Matrix.mulVec_zero] at h

lemma pinned (x : Row) (hx : x 0 = 0) : spike *ᵥ x = 0 := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  change _ = (0 : K)
  apply sum_eq_zero
  intro j _
  by_cases h : j = 0
  · subst j
    rw [hx, mul_zero]
  · simp [spike, h]

lemma unique (z : Z) (x y : Row) (hx : shifted z *ᵥ x = y)
    (hy : shifted z *ᵥ y = x) (p : x 0 = 0) : x = 0 ∧ y = 0 := by
  have diff : x-y = 0 := by
    apply inject z true
    change (shifted z + 1) *ᵥ (x-y) = 0
    rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec, hx, hy]
    abel
  have eq := sub_eq_zero.mp diff
  rw [← eq] at hx ⊢
  have zero : x = 0 := by
    apply inject z false
    change (shifted z - 1 + spike) *ᵥ x = 0
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hx, pinned _ p, sub_self, add_zero]
  exact ⟨zero,zero⟩

def Expands (f : Row → K) : Prop := ∀ x : Row, ∑ i : I, f (unitRow i) * x i = f x

lemma eval_expands (j : I) : Expands (fun x => x j) := by
  intro x
  simp [unitRow, ite_mul]

lemma neg_sub_expands {f g : Row → K} (a : Expands f) (b : Expands g) :
    Expands (fun x => -f x - g x) := by
  intro x
  simp only [sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, a x, b x]

lemma one_expands (j : I) : Expands (fun x => atOne x j) := by
  unfold atOne
  by_cases h : j.val%6 < 3
  · simp [Expands, h]
  simp only [if_neg h]
  exact neg_sub_expands (eval_expands _) (eval_expands _)

lemma two_expands (j : I) : Expands (fun x => atTwo x j) := by
  unfold atTwo
  refine neg_sub_expands (f := fun x => if j.val%6 < 3 then x (reflCol 1 j) else atOne x j)
    (g := fun x => if (prev j).val%6 < 3 then x (reflCol 3 j) else atOne x (prev j)) ?_ ?_
  · by_cases h : j.val%6 < 3
    · simp only [if_pos h]
      exact eval_expands _
    · simp only [if_neg h]
      exact one_expands _
  · by_cases h : (prev j).val%6 < 3
    · simp only [if_pos h]
      exact eval_expands _
    · simp only [if_neg h]
      exact one_expands _

lemma start (x : Row) (i : I) : (stage 0 *ᵥ x) i = atTwo x i := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [start_ok]
  exact two_expands i x

lemma step (z : Z) (x : Row) (i : I) :
    (stage (advance z) *ᵥ x) i = -(stage z *ᵥ x) i - (stage z *ᵥ x) (prev i) := by
  simp only [Matrix.mulVec_apply_eq_sum, step_ok, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib]

lemma propagate (a : ℕ → Row) (n : ℕ)
    (h1 : ∀ i, a 2 i = atTwo (a 0) i)
    (h2 : ∀ j, 2 ≤ j → j < n+2 → ∀ i, a (j+1) i = -a j i - a j (prev i)) :
    a (n+2) = stage (height n) *ᵥ a 0 := by
  induction n with
  | zero =>
    funext i
    exact (h1 i).trans (start _ _).symm
  | succ n ih =>
    have eq := ih (fun j hj hk => h2 j hj (by omega))
    funext i
    change a (n+2+1) i = (stage (advance (height n)) *ᵥ a 0) i
    rw [h2 (n+2) (by omega) (by omega) i, eq, step]

lemma deliver (a : ℕ → Row) (n : ℕ) (y : Row)
    (h1 : ∀ i, a 2 i = atTwo (a 0) i)
    (h2 : ∀ j, 2 ≤ j → j < n+2 → ∀ i, a (j+1) i = -a j i - a j (prev i))
    (h3 : ∀ i, a (n+2) i = y (move (gap (height n)) i)) :
    shifted (height n) *ᵥ a 0 = y := by
  funext i
  change (stage (height n) *ᵥ a 0) (index (height n) i) = y i
  rw [← propagate a n h1 h2, h3, index_move]

end Seed

namespace Strip
noncomputable section
open scoped Classical

variable (s : Strip)

abbrev Rows := Bool → ℕ → ℤ → K

def inside (i : ℤ) := 0 ≤ i ∧ i < 2*s.q

def seq (x : Node → K) (j : ℕ) (i : ℤ) : K :=
  if j = 0 then x (0,1,i) else
  if j = 1 ∧ s.marked i then 0 else x (j-1,0,s.mir 2 i)

def view (x : Node → K) (l : Bool) (v : Node) := if l then x (s.flip v) else x v
def book (x : Node → K) : Rows := fun l => s.seq (s.view x l)

structure System (s : Strip) (a : Rows) : Prop where
  one : ∀ l i, s.inside i → a l 1 i =
    if s.marked i then 0 else -a l 0 i - a l 0 (s.dec i)
  two : ∀ l i, s.inside i → a l 2 i =
    -(if s.marked i then a l 0 (s.mir 1 i) else a l 1 i) -
      (if s.marked (s.dec i) then a l 0 (s.mir 3 i) else a l 1 (s.dec i))
  more : ∀ l j, 2 ≤ j → j ≤ s.t → ∀ i, s.inside i →
    a l (j+1) i = -a l j i - a l j (s.dec i)
  last : ∀ l i, s.inside i → a l (s.t+1) i = a (!l) 0 (s.adv s.b i)

lemma dec_in {i : ℤ} (h : s.inside i) : s.inside (s.dec i) := by
  have hb := s.bounds
  simp only [inside, dec] at *
  omega

lemma mir_in {i : ℤ} (h : s.inside i) : s.inside (s.mir 2 i) := by
  have hb := s.bounds
  simp only [inside, mir] at *
  omega

lemma mir_mark {i : ℤ} (h : s.inside i) : s.marked (s.mir 2 i) ↔ s.marked i := by
  have hb := s.bounds
  simp only [inside, mir, marked] at *
  omega

lemma mir_inv {i : ℤ} (h : s.inside i) : s.mir 2 (s.mir 2 i) = i := by
  have hb := s.bounds
  simp only [inside, mir] at *
  omega

lemma mir_next {i : ℤ} (h : s.inside i) :
    s.inc (s.mir 2 i) = s.mir 2 (s.dec i) ∧ s.inc (s.mir 2 i) = s.mir 3 i ∧
    s.dec (s.mir 2 i) = s.mir 1 i := by
  have hb := s.bounds
  simp only [inside, mir, inc, dec] at *
  omega

lemma view_kernel (x : Node → K) (hx : Kernel s.graph x) (l) : Kernel s.graph (s.view x l) := by
  intro v hv
  cases l with
  | false => exact hx v hv
  | true =>
    change x (s.flip (s.graph.nb v 0)) + x (s.flip (s.graph.nb v 1)) +
      x (s.flip (s.graph.nb v 2)) = 0
    rw [s.flip_nb v hv 0 (by decide), s.flip_nb v hv 1 (by decide),
      s.flip_nb v hv 2 (by decide)]
    exact hx _ (s.flip_vertex v hv).1

lemma solve3 (x y z : K) (h : x + y + z = 0) : x = -y - z := by
  calc
    x = x + y + z - y - z := by abel
    _ = -y - z := by rw [h, zero_sub]

lemma seq_zero (x : Node → K) (i) : s.seq x 0 i = x (0,1,i) := rfl

lemma seq_succ (x : Node → K) (j : ℕ) (hj : 1 ≤ j) (i) :
    s.seq x (j+1) i = x (j,0,s.mir 2 i) := by
  simp only [seq, if_neg (show j+1 ≠ 0 by omega), if_neg
    (show ¬(j+1 = 1 ∧ s.marked i) by omega), Nat.add_sub_cancel]

lemma one_eq (x : Node → K) (hx : Kernel s.graph x) (i : ℤ) (hi : s.inside i) :
    s.seq x 1 i = if s.marked i then 0 else -s.seq x 0 i - s.seq x 0 (s.dec i) := by
  have hb := s.bounds
  by_cases h : s.marked i
  · simp [seq, h]
  · have hv : (0,0,i) ∈ s.graph.vertices := by
      rw [vertex, valid]
      exact ⟨by omega, by omega, hi.1, hi.2, Or.inr (Or.inr h), Or.inr (Or.inl (by decide))⟩
    have e := hx (0,0,i) hv
    have a : ¬(0 = s.t ∧ s.upper i) := fun z => by omega
    have b : ¬(0 = s.t ∧ s.upper (s.dec i)) := fun z => by omega
    simp only [nbr, reverse, if_pos rfl, if_neg a, if_neg b] at e
    rw [if_neg h]
    change s.seq x 1 i = -x (0,1,i) - x (0,1,s.dec i)
    have se : s.seq x 1 i = x (0,0,s.mir 2 i) := by simp [seq, h]
    rw [se]
    exact solve3 _ _ _ e

lemma two_eq (x : Node → K) (hx : Kernel s.graph x) (i : ℤ) (hi : s.inside i) :
    s.seq x 2 i =
      -(if s.marked i then s.seq x 0 (s.mir 1 i) else s.seq x 1 i) -
       (if s.marked (s.dec i) then s.seq x 0 (s.mir 3 i) else s.seq x 1 (s.dec i)) := by
  have hb := s.bounds
  have hm := s.mir_in hi
  have hv := (s.vertex).mpr (s.down (j := 0) (by omega) hm.1 hm.2)
  have e := hx _ hv
  obtain ⟨a,b,c⟩ := s.mir_next hi
  have h1 : s.marked (s.mir 2 i) ↔ s.marked i := s.mir_mark hi
  have h2 : s.marked (s.inc (s.mir 2 i)) ↔ s.marked (s.dec i) := by
    rw [a]
    exact s.mir_mark (s.dec_in hi)
  have htop : (0 : ℕ) ≠ s.t := by omega
  rw [s.seq_succ x 1 (by decide)]
  simp only [nbr, reverse, if_neg htop, h1, h2, true_and, eq_self_iff_true] at e
  by_cases l : s.marked i <;> by_cases r' : s.marked (s.dec i) <;>
    simp [l, r', seq, c, a, ← b] at e ⊢ <;> exact solve3 _ _ _ e

lemma more_eq (x : Node → K) (hx : Kernel s.graph x) (j) (hj : 2 ≤ j) (ht : j ≤ s.t)
    (i : ℤ) (hi : s.inside i) :
    s.seq x (j+1) i = -s.seq x j i - s.seq x j (s.dec i) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hm := s.mir_in hi
  have hv := s.vertex.mpr (s.down (j := n) (by omega) hm.1 hm.2)
  have e := hx _ hv
  have a : n ≠ s.t := by omega
  have b : ¬(n = 0 ∧ s.marked (s.mir 2 i)) := fun h => by omega
  have c : ¬(n = 0 ∧ s.marked (s.inc (s.mir 2 i))) := fun h => by omega
  simp only [nbr, reverse, if_neg a, if_neg b, if_neg c] at e
  rw [(s.mir_next hi).1] at e
  rw [s.seq_succ x (n+1) (by omega), s.seq_succ x n (by omega), s.seq_succ x n (by omega)]
  exact solve3 _ _ _ e

lemma end_eq (x : Node → K) (l : Bool) (i : ℤ) (hi : s.inside i) :
    s.book x l (s.t+1) i = s.book x (!l) 0 (s.adv s.b i) := by
  have hb := s.bounds
  have h1 : s.mir (s.b+2 : ℤ) (s.adv s.b i) = s.mir 2 i := by
    simp only [inside, mir, adv] at hi ⊢
    omega
  have h2 : s.mir (s.b+2 : ℤ) (s.mir 2 i) = s.adv s.b i := by
    simp only [inside, mir, adv] at hi ⊢
    omega
  unfold book
  rw [s.seq_succ _ _ s.tall, s.seq_zero]
  cases l <;> simp [view, flip, h1, h2]

lemma equations (x : Node → K) (hx : Kernel s.graph x) : s.System (s.book x) where
  one l := s.one_eq _ (s.view_kernel x hx l)
  two l := s.two_eq _ (s.view_kernel x hx l)
  more l := s.more_eq _ (s.view_kernel x hx l)
  last := s.end_eq x

end
end Strip

/- Reading a regular column from right to left is invertible. -/
namespace Sweep

abbrev State (t b : ℕ) := Bool → Fin (t+1+b) → K

variable (t b : ℕ)

def ix (j : ℕ) : Fin (t+1+b) := ⟨if j < t+1+b then j else 0, by split <;> omega⟩

lemma iv {j} (hj : j < t+1+b) : (ix t b j).val = j := if_pos hj

def step (x : State t b) : State t b := fun l j =>
  if j.val < t+1 then -x l j - x l (ix t b (j.val+1))
  else if j.val+1 < t+1+b then x l (ix t b (j.val+1))
  else x (!l) (ix t b 0)

lemma step_at (x : State t b) (l : Bool) (j : ℕ) (hj : j < t+1+b) :
    step t b x l (ix t b j) =
      if j < t+1 then -x l (ix t b j) - x l (ix t b (j+1))
      else if j+1 < t+1+b then x l (ix t b (j+1))
      else x (!l) (ix t b 0) := by
  simp only [step, iv t b hj]

lemma injective (hb : 1 ≤ b) : Function.Injective (step t b) := by
  intro x y e
  have h (l : Bool) (j : ℕ) (hj : j < t+1+b) :=
    congrFun (congrFun e l) (ix t b j)
  have eq (l : Bool) (j : ℕ) (hj : j < t+1+b) :
      x l (ix t b j) = y l (ix t b j) := by
    induction j with
    | zero =>
      have a := h (!l) (t+b) (by omega)
      simp only [step_at t b _ _ (t+b) (by omega),
        if_neg (show ¬ t+b < t+1 by omega),
        if_neg (show ¬ t+b+1 < t+1+b by omega), Bool.not_not] at a
      exact a
    | succ j ih =>
      change j+1 < t+1+b at hj
      have a := h l j (by omega)
      simp only [step_at t b _ _ j (by omega), if_pos hj] at a
      by_cases hj' : j < t+1
      · simp only [if_pos hj', ih (by omega)] at a
        exact sub_right_inj.mp a
      · simpa only [if_neg hj'] using a
  funext l j
  have r : ix t b j.val = j := Fin.ext (iv t b j.isLt)
  simpa only [r] using eq l j.val j.isLt

lemma zero : step t b 0 = 0 := by
  funext l j
  simp [step]

lemma period (hb : 1 ≤ b) : ∃ p : ℕ, 0 < p ∧ ∀ x : State t b, (step t b)^[p] x = x := by
  obtain ⟨m,n,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => (step t b)^[j])
  have cancel (i j : ℕ) (hij : i < j) (a : (step t b)^[i] = (step t b)^[j]) :
      ∃ p : ℕ, 0 < p ∧ ∀ x : State t b, (step t b)^[p] x = x := by
    refine ⟨j-i, by omega, fun x => ?_⟩
    apply (injective t b hb).iterate i
    rw [← Function.iterate_add_apply, show i + (j-i) = j by omega, ← a]
  rcases lt_or_gt_of_ne h with hl | hl
  · exact cancel m n hl e
  · exact cancel n m hl e.symm

end Sweep

namespace Strip
noncomputable section
open scoped Classical

variable (s : Strip)

def state (a : Rows) (i : ℤ) : Sweep.State s.t s.b := fun l j =>
  if j.val < s.t+1 then a l j.val i
  else a (!l) 0 (s.adv (s.t+1+s.b-j.val : ℕ) i)

def Resonant : Prop :=
  ∃ n : ℕ, s.q = 6 + (n : ℤ) ∧
    ∀ v : Sweep.State s.t s.b, (Sweep.step s.t s.b)^[n] v = v

lemma at_row (a : Rows) (l : Bool) (j : ℕ) (i : ℤ) (hj : j ≤ s.t) :
    s.state a i l (Sweep.ix s.t s.b j) = a l j i := by
  simp only [state, Sweep.iv s.t s.b (show j < s.t+1+s.b by omega),
    if_pos (show j < s.t+1 by omega)]

lemma regular {a : Rows} (ha : s.System a) (l : Bool) {i : ℤ} (hi : s.inside i)
    (hm : ¬s.marked i) (hd : ¬s.marked (s.dec i)) (j : ℕ) (hj : j ≤ s.t) :
    a l (j+1) i = -a l j i - a l j (s.dec i) := by
  rcases show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega with rfl | rfl | h
  · rw [ha.one l i hi, if_neg hm]
  · rw [ha.two l i hi, if_neg hm, if_neg hd]
  · exact ha.more l j h hj i hi

lemma at_next {a : Rows} (ha : s.System a) (l : Bool) {i : ℤ} (hi : s.inside i)
    (j : ℕ) (hj : j ≤ s.t) :
    s.state a i l (Sweep.ix s.t s.b (j+1)) = a l (j+1) i := by
  by_cases h : j < s.t
  · exact s.at_row a l _ i h
  have hh : j = s.t := by omega
  subst j
  have hb := s.low
  simp only [state, Sweep.iv s.t s.b (show s.t+1 < s.t+1+s.b by omega),
    if_neg (lt_irrefl (s.t+1)), show s.t+1+s.b-(s.t+1) = s.b by omega, ha.last l i hi]

lemma back {a : Rows} (ha : s.System a) (o i : ℤ) (ho : o = 0 ∨ o = s.q)
    (hi : o+4 ≤ i) (hu : i < o+s.q) :
    s.state a (i-1) = Sweep.step s.t s.b (s.state a i) := by
  have hb := s.bounds
  have hi' : s.inside i := by unfold inside; omega
  have di : s.dec i = i-1 := by unfold dec; omega
  have hm : ¬s.marked i := by unfold marked; omega
  have hd : ¬s.marked (s.dec i) := by rw [di]; unfold marked; omega
  funext l j
  have hj := j.isLt
  by_cases h : j.val < s.t+1
  · have e := s.regular ha l hi' hm hd j.val (by omega)
    rw [di] at e
    simp only [Sweep.step, if_pos h, s.at_next ha l hi' j.val (by omega)]
    change s.state a (i-1) l j = -s.state a i l j - a l (j.val+1) i
    simp only [state, if_pos h, e]
    abel
  · simp only [Sweep.step, if_neg h]
    by_cases h' : j.val+1 < s.t+1+s.b
    · simp only [if_pos h', state, Sweep.iv s.t s.b h', if_neg h,
        if_neg (show ¬ j.val+1 < s.t+1 by omega)]
      congr 1
      unfold adv
      omega
    · rw [if_neg h', s.at_row a (!l) 0 i (by omega)]
      simp only [state, if_neg h]
      congr 1
      unfold adv
      omega

lemma sweep {a : Rows} (ha : s.System a) (o i : ℤ) (ho : o = 0 ∨ o = s.q)
    (hi : o+5 ≤ i) (n : ℕ) (hu : i+n < o+s.q) :
    s.state a i = (Sweep.step s.t s.b)^[n] (s.state a (i+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := s.back ha o (i+(n.succ : ℤ)) ho (by omega) hu
    rw [show i+(n.succ : ℤ)-1 = i+n by omega] at h
    rw [Function.iterate_succ_apply, ← h]
    exact ih (by omega)

lemma seam {a : Rows} (ha : s.System a) (hp : s.Resonant) (o : ℤ) (ho : o = 0 ∨ o = s.q) :
    s.state a (o+5) = s.state a (o+s.q-1) := by
  obtain ⟨n,hn,h⟩ := hp
  have e := s.sweep ha o (o+5) ho le_rfl n (by omega)
  rwa [h, show o+5+(n : ℤ) = o+s.q-1 by omega] at e

lemma seam_row {a : Rows} (ha : s.System a) (hp : s.Resonant) (o : ℤ) (ho : o = 0 ∨ o = s.q)
    (l : Bool) (j : ℕ) (hj : j ≤ s.t) : a l j (o+5) = a l j (o+s.q-1) := by
  rw [← s.at_row a l j _ hj, s.seam ha hp o ho, s.at_row a l j _ hj]

lemma seam_delay {a : Rows} (ha : s.System a) (hp : s.Resonant) (o : ℤ) (ho : o = 0 ∨ o = s.q)
    (l : Bool) (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ s.b) :
    a l 0 (s.adv d (o+5)) = a l 0 (s.adv d (o+s.q-1)) := by
  let j := s.t+1+s.b-d
  have hj : j < s.t+1+s.b := by unfold j; omega
  have h := congrFun (congrFun (s.seam ha hp o ho) (!l)) (Sweep.ix s.t s.b j)
  have h1 : ¬ j < s.t+1 := by unfold j; omega
  have h2 : s.t+1+s.b-j = d := by unfold j; omega
  simpa only [state, Sweep.iv _ _ hj, if_neg h1, h2, Bool.not_not] using h

def keep (i : Seed.I) : ℤ := if i.val < 6 then (i.val : ℤ) else s.q+i.val-6

def cut (a : Rows) (l : Bool) (j : ℕ) : Seed.Row := fun i => a l j (s.keep i)

lemma keep_in (i : Seed.I) : s.inside (s.keep i) := by
  have hb := s.bounds
  have hi := i.isLt
  unfold inside keep
  omega

lemma keep_marks (i : Seed.I) : s.marked (s.keep i) ↔ i.val%6 < 3 := by
  have hb := s.bounds
  have hi := i.isLt
  unfold marked keep
  omega

lemma prev_marks (i : Seed.I) : s.marked (s.dec (s.keep i)) ↔ (Seed.prev i).val%6 < 3 := by
  have hb := s.bounds
  have hi := i.isLt
  simp only [marked, dec, keep, Seed.prev]
  omega

def Matches (i k : ℤ) : Prop :=
  i = k ∨ (i = s.q-1 ∧ k = 5) ∨ (i = 2*s.q-1 ∧ k = s.q+5)

lemma equal_at {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) (j : ℕ) (hj : j ≤ s.t)
    {i k} (h : s.Matches i k) : a l j i = a l j k := by
  rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [h]
  · simpa only [zero_add] using (s.seam_row ha hp 0 (Or.inl rfl) l j hj).symm
  · rw [show 2*s.q-1 = s.q+s.q-1 by omega]
    exact (s.seam_row ha hp _ (Or.inr rfl) l j hj).symm

lemma keep_prev (i : Seed.I) : s.Matches (s.dec (s.keep i)) (s.keep (Seed.prev i)) := by
  have hb := s.bounds
  have hi := i.isLt
  simp only [Matches, dec, keep, Seed.prev]
  omega

lemma reflect_one (i : Seed.I) (h : i.val%6 < 3) :
    s.Matches (s.mir 1 (s.keep i)) (s.keep (Seed.reflCol 1 i)) := by
  have hb := s.bounds
  have hi := i.isLt
  simp only [Matches, mir, keep, Seed.reflCol]
  omega

lemma reflect_three (i : Seed.I) (h : (Seed.prev i).val%6 < 3) :
    s.Matches (s.mir 3 (s.keep i)) (s.keep (Seed.reflCol 3 i)) := by
  have hb := s.bounds
  have hi := i.isLt
  simp only [Matches, mir, keep, Seed.reflCol, Seed.prev] at h ⊢
  omega

set_option maxHeartbeats 2000000 in
lemma move_col {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) (i : Seed.I) :
    a l 0 (s.adv s.b (s.keep i)) = a l 0 (s.keep (Seed.move s.b i)) := by
  have hb := s.bounds
  have hi := i.isLt
  rcases show i.val+s.b < 6 ∨ (i.val < 6 ∧ 6 ≤ i.val+s.b) ∨
      (6 ≤ i.val ∧ i.val+s.b < 12) ∨ 12 ≤ i.val+s.b by omega with h | h | h | h
  · congr 1
    simp only [adv, keep, Seed.move]
    omega
  · have e := s.seam_delay ha hp 0 (Or.inl rfl) l (i.val+s.b-5) (by omega) (by omega)
    refine Eq.trans ?_ (e.trans ?_)
    · congr 1
      simp only [adv, keep]
      omega
    · congr 1
      simp only [adv, keep, Seed.move]
      omega
  · congr 1
    simp only [adv, keep, Seed.move]
    omega
  · have e := s.seam_delay ha hp s.q (Or.inr rfl) l (i.val+s.b-11) (by omega) (by omega)
    refine Eq.trans ?_ (e.trans ?_)
    · congr 1
      simp only [adv, keep]
      omega
    · congr 1
      simp only [adv, keep, Seed.move]
      omega

lemma cut_one {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) (i : Seed.I) :
    s.cut a l 1 i = Seed.atOne (s.cut a l 0) i := by
  unfold cut Seed.atOne
  rw [ha.one l _ (s.keep_in i), s.equal_at ha hp l 0 (by omega) (s.keep_prev i)]
  by_cases hm : i.val%6 < 3
  · rw [if_pos hm, if_pos ((s.keep_marks i).mpr hm)]
  · rw [if_neg hm, if_neg (mt (s.keep_marks i).mp hm)]

lemma cut_two {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) (i : Seed.I) :
    s.cut a l 2 i = Seed.atTwo (s.cut a l 0) i := by
  change a l 2 (s.keep i) = _
  rw [ha.two l _ (s.keep_in i), s.equal_at ha hp l 1 s.tall (s.keep_prev i)]
  unfold Seed.atTwo
  rw [← s.cut_one ha hp l i, ← s.cut_one ha hp l (Seed.prev i)]
  have left : (if s.marked (s.keep i) then a l 0 (s.mir 1 (s.keep i)) else a l 1 (s.keep i)) =
      (if i.val%6 < 3 then s.cut a l 0 (Seed.reflCol 1 i) else s.cut a l 1 i) := by
    by_cases hm : i.val%6 < 3
    · rw [if_pos hm, if_pos ((s.keep_marks i).mpr hm)]
      exact s.equal_at ha hp l 0 (by omega) (s.reflect_one i hm)
    · simp only [if_neg hm, if_neg (mt (s.keep_marks i).mp hm), cut]
  have right : (if s.marked (s.dec (s.keep i)) then a l 0 (s.mir 3 (s.keep i))
                else a l 1 (s.keep (Seed.prev i))) =
      (if (Seed.prev i).val%6 < 3 then s.cut a l 0 (Seed.reflCol 3 i)
       else s.cut a l 1 (Seed.prev i)) := by
    by_cases hm : (Seed.prev i).val%6 < 3
    · rw [if_pos hm, if_pos ((s.prev_marks i).mpr hm)]
      exact s.equal_at ha hp l 0 (by omega) (s.reflect_three i hm)
    · simp only [if_neg hm, if_neg (mt (s.prev_marks i).mp hm), cut]
  rw [left, right]

lemma cut_more {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) (j : ℕ)
    (hj : 2 ≤ j) (ht : j ≤ s.t) (i : Seed.I) :
    s.cut a l (j+1) i = -s.cut a l j i - s.cut a l j (Seed.prev i) := by
  unfold cut
  rw [ha.more l j hj ht _ (s.keep_in i), s.equal_at ha hp l j ht (s.keep_prev i)]

lemma gap_eq : Seed.gap (Seed.height (s.t-1)) = s.b := by
  have h := Seed.height_phase (s.t-1)
  have hb := s.bounds
  have hs := s.align
  unfold Seed.gap
  omega

open Matrix in
lemma deliver {a : Rows} (ha : s.System a) (hp : s.Resonant) (l : Bool) :
    Seed.shifted (Seed.height (s.t-1)) *ᵥ s.cut a l 0 = s.cut a (!l) 0 := by
  have ht := s.tall
  refine Seed.deliver (s.cut a l) (s.t-1) (s.cut a (!l) 0) (s.cut_two ha hp l) ?_ ?_
  · exact fun j hj hu => s.cut_more ha hp l j hj (by omega)
  · intro i
    rw [s.gap_eq, show s.t-1+2 = s.t+1 by omega]
    unfold cut
    rw [ha.last l _ (s.keep_in i), s.move_col ha hp]

lemma cut_zero {a : Rows} (ha : s.System a) (hp : s.Resonant) (hx : a false 0 0 = 0)
    (l : Bool) (j : ℕ) (hj : j ≤ s.t+1) : s.cut a l j = 0 := by
  have hp0 : s.cut a false 0 0 = 0 := hx
  have h := Seed.unique _ (s.cut a false 0) (s.cut a true 0)
    (s.deliver ha hp false) (s.deliver ha hp true) hp0
  have z : s.cut a l 0 = 0 := by cases l; exact h.1; exact h.2
  induction j with
  | zero => exact z
  | succ j ih =>
    funext i
    change s.cut a l (j+1) i = 0
    rcases show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega with rfl | rfl | h'
    · rw [s.cut_one ha hp, z]
      simp [Seed.atOne]
    · rw [s.cut_two ha hp, z]
      simp [Seed.atTwo, Seed.atOne]
    · rw [s.cut_more ha hp l j h' (by omega), ih (by omega)] <;> simp

lemma short_zero {a : Rows} (ha : s.System a) (hp : s.Resonant) (hx : a false 0 0 = 0)
    (l : Bool) (j : ℕ) (hj : j ≤ s.t+1) (i : ℤ)
    (hi : (0 ≤ i ∧ i ≤ 5) ∨ (s.q ≤ i ∧ i ≤ s.q+5)) : a l j i = 0 := by
  have hw := s.bounds
  obtain ⟨k,hk⟩ : ∃ k : Seed.I, s.keep k = i := by
    rcases hi with h | h
    · refine ⟨⟨i.toNat, by omega⟩, ?_⟩
      simp only [keep]
      omega
    · refine ⟨⟨(i-s.q+6).toNat, by omega⟩, ?_⟩
      simp only [keep]
      omega
  rw [← hk]
  exact congrFun (s.cut_zero ha hp hx l j hj) k

lemma end_zero {a : Rows} (ha : s.System a) (hp : s.Resonant) (hx : a false 0 0 = 0)
    (o) (ho : o = 0 ∨ o = s.q) : s.state a (o+s.q-1) = 0 := by
  have hb := s.bounds
  funext l j
  have hj := j.isLt
  change s.state a (o+s.q-1) l j = 0
  unfold state
  split
  · rename_i h
    rw [← s.seam_row ha hp o ho l j.val (by omega)]
    exact s.short_zero ha hp hx l j.val (by omega) (o+5) (by omega)
  · apply s.short_zero ha hp hx (!l) 0 (by omega)
    unfold adv
    omega

lemma row_zero {a : Rows} (ha : s.System a) (hp : s.Resonant) (hx : a false 0 0 = 0)
    (l : Bool) (j : ℕ) (hj : j ≤ s.t) (i : ℤ) (hi : s.inside i) : a l j i = 0 := by
  have hb := s.bounds
  obtain ⟨lo,hu⟩ := hi
  by_cases h : (0 ≤ i ∧ i ≤ 5) ∨ (s.q ≤ i ∧ i ≤ s.q+5)
  · exact s.short_zero ha hp hx l j (by omega) i h
  let o := if i < s.q then (0 : ℤ) else s.q
  have ho : o = 0 ∨ o = s.q := by dsimp only [o]; split_ifs <;> simp
  have h1 : o+5 ≤ i := by dsimp only [o]; split_ifs <;> omega
  have h2 : i < o+s.q := by dsimp only [o]; split_ifs <;> omega
  let n := (o+s.q-1-i).toNat
  have hn : i+n = o+s.q-1 := by unfold n; omega
  have eq := s.sweep ha o i ho h1 n (by omega)
  rw [hn, s.end_zero ha hp hx o ho, Function.iterate_fixed (Sweep.zero s.t s.b)] at eq
  rw [← s.at_row a l j i hj]
  exact congrFun (congrFun eq l) (Sweep.ix s.t s.b j)

lemma all_zero {a : Rows} (ha : s.System a) (hp : s.Resonant) (hx : a false 0 0 = 0)
    (l : Bool) (j : ℕ) (hj : j ≤ s.t+1) (i : ℤ) (hi : s.inside i) : a l j i = 0 := by
  by_cases h : j ≤ s.t
  · exact s.row_zero ha hp hx l j h i hi
  rw [show j = s.t+1 by omega, ha.last l i hi]
  apply s.row_zero ha hp hx (!l) 0 (by omega)
  have hb := s.bounds
  simp only [inside, adv] at hi ⊢
  omega

lemma up_zero (hp : s.Resonant) {x : Node → K} (hx : Kernel s.graph x) (h0 : x (0,1,0) = 0)
    (l : Bool) (j : ℕ) (i : ℤ) (hv : (j,0,i) ∈ s.graph.vertices) : s.view x l (j,0,i) = 0 := by
  rw [vertex] at hv
  have hi : s.inside i := ⟨hv.2.2.1, hv.2.2.2.1⟩
  have z := s.all_zero (s.equations x hx) hp h0 l (j+1)
    (Nat.succ_le_succ hv.1) _ (s.mir_in hi)
  have h : ¬ (j+1 = 1 ∧ s.marked (s.mir 2 i)) := by
    rw [s.mir_mark hi]
    have := hv.2.2.2.2.1
    intro h
    rcases this with a | b | c
    · omega
    · exact b rfl
    · exact c h.2
  simpa only [book, seq, if_neg (show j+1 ≠ 0 by omega), if_neg h,
    Nat.add_sub_cancel, s.mir_inv hi] using z

lemma root_mod (hp : s.Resonant) (x : Node → K) (hx : Kernel s.graph x)
    (h0 : x (0,1,0) = 0) (v : Node) (hv : v ∈ s.graph.vertices) : x v = 0 := by
  rcases v with ⟨j,a,i⟩
  rcases s.kinds (s.vertex.mp hv) with rfl | rfl
  · exact s.up_zero hp hx h0 false j i hv
  · obtain ⟨h,k⟩ := s.flip_vertex (j,1,i) hv
    have z := s.up_zero hp hx h0 true (s.t-j) (s.mir (s.b+2 : ℤ) i) h
    change x (s.flip (s.flip (j,1,i))) = 0 at z
    rwa [k] at z

lemma neighbor {v} (hv : v ∈ s.graph.vertices) (p : ℕ) (hp : p < 3) :
    s.graph.nb v p ∈ s.graph.vertices :=
  (s.simple (v,p) (dm.mpr ⟨hv,hp⟩)).1

lemma descent (hp : s.Resonant) (n : ℕ) (f : Node → ℤ) (hf : Kernel s.graph f)
    (h0 : f (0,1,0) = 0) (v : Node) (hv : v ∈ s.graph.vertices)
    (lo : -(n : ℤ) ≤ f v) (hi : f v ≤ (n : ℤ)) : f v = 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    have hc : Kernel s.graph (fun u => (f u : K)) := by
      intro u hu
      simp only [← Int.cast_add, hf u hu, Int.cast_zero]
    let g := fun u => f u / 13
    have div (u) (hu : u ∈ s.graph.vertices) : f u = g u * 13 := by
      have h := s.root_mod hp _ hc (by simp [h0]) u hu
      have hd : (13 : ℤ) ∣ f u := (ZMod.intCast_zmod_eq_zero_iff_dvd (f u) 13).mp h
      exact (Int.ediv_mul_cancel hd).symm
    have hg : Kernel s.graph g := by
      intro u hu
      have e := hf u hu
      rw [div _ (s.neighbor hu 0 (by decide)), div _ (s.neighbor hu 1 (by decide)),
        div _ (s.neighbor hu 2 (by decide))] at e
      omega
    have eq := div v hv
    have z := ih g hg (by simp [g, h0]) (by omega) (by omega)
    omega

lemma common_denominator (S : Finset Node) (x : Node → ℚ) :
    ∃ (d : ℤ) (f : Node → ℤ), d ≠ 0 ∧ ∀ v ∈ S, (f v : ℚ) = d * x v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, one_ne_zero, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨d,f,hd,hf⟩ := ih
    have hn := (x a).den_ne_zero
    have hq : ((x a).den : ℚ) ≠ 0 := by exact_mod_cast hn
    have he : ((x a).num : ℚ) = x a * (x a).den :=
      (div_eq_iff hq).mp (x a).num_div_den
    refine ⟨d * (x a).den,
      fun v => if v = a then d * (x a).num else f v * (x a).den,
      mul_ne_zero hd (by exact_mod_cast hn), ?_⟩
    intro v hv
    by_cases e : v = a
    · subst v
      simp only [if_true, Int.cast_mul, Int.cast_natCast, he]
      ring
    · have hv' := (mem_insert.mp hv).resolve_left e
      simp only [if_neg e, Int.cast_mul, Int.cast_natCast, hf v hv']
      ring

lemma root_rat (hp : s.Resonant) (x : Node → ℚ) (hx : InKernel s.graph x)
    (h0 : x (0,1,0) = 0) (v : Node) (hv : v ∈ s.graph.vertices) : x v = 0 := by
  obtain ⟨d,f,hd,hf⟩ := common_denominator s.graph.vertices x
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hb := s.bounds
  have hr : (0,1,0) ∈ s.graph.vertices :=
    s.vertex.mpr (s.down (j := 0) (i := 0) (by omega) le_rfl (by omega))
  have f0 : f (0,1,0) = 0 := by
    have h := hf _ hr
    rw [h0, mul_zero] at h
    exact_mod_cast h
  have he : Kernel s.graph f := by
    intro u hu
    have h : (f (s.graph.nb u 0) : ℚ) + f (s.graph.nb u 1) + f (s.graph.nb u 2) = 0 := by
      rw [hf _ (s.neighbor hu 0 (by decide)), hf _ (s.neighbor hu 1 (by decide)),
        hf _ (s.neighbor hu 2 (by decide)), ← mul_add, ← mul_add, hx u hu, mul_zero]
    exact_mod_cast h
  have z := s.descent hp (f v).natAbs f he f0 v hv (by omega) (by omega)
  have h : (d : ℚ) * x v = 0 := by rw [← hf v hv, z, Int.cast_zero]
  exact (mul_eq_zero.mp h).resolve_left hd'

lemma nut (hp : s.Resonant) : IsNut s.graph := by
  refine ⟨le_trans (by decide : 2 ≤ 4) s.fullerene.2.1.1,
    vector, s.zero_vec, fun v _ => full v, ?_⟩
  intro x hx
  let c := x (0,1,0)
  let y := fun v => x v - c * vector v
  have hy : InKernel s.graph y := by
    intro v hv
    unfold y
    linear_combination (hx v hv) - c * (s.zero_vec v hv)
  have h0 : y (0,1,0) = 0 := by simp [y, c, root_value]
  exact ⟨c, fun v hv => sub_eq_zero.mp (s.root_rat hp y hy h0 v hv)⟩

end
end Strip

lemma family (r : ℕ) (hr : 3 ≤ r) (N : ℕ) :
    ∃ s : Strip, s.r = r ∧ (N : ℤ) ≤ s.q ∧ s.Resonant := by
  let b := if r%3 = 0 then 2 else if r%3 = 1 then 1 else 3
  let t := r-b
  have hb : 1 ≤ b ∧ b ≤ 3 ∧ 1 ≤ t ∧ t+b = r ∧ (t+1)%3 = b%3 := by
    unfold t b
    split_ifs <;> omega
  obtain ⟨p, hp, per⟩ := Sweep.period t b hb.1
  let a := N+2*r+12
  have ha : N+2*r+12 ≤ a*p := Nat.le_mul_of_pos_right a hp
  let n := 3*(a*p)
  let q : ℤ := 6+(n : ℤ)
  have hw : 2*((t : ℤ)+b)+12 ≤ q := by unfold q n; omega
  have hn : (N : ℤ) ≤ q := by unfold q n; omega
  have hq : q%3 = 0 := by unfold q n; omega
  let s : Strip := ⟨t,b,q,hb.2.2.1,hb.1,hb.2.1,hb.2.2.2.2,hw,hq⟩
  refine ⟨s,hb.2.2.2.1,hn,n,rfl,?_⟩
  intro v
  change (Sweep.step t b)^[n] v = v
  rw [show n = p*(3*a) by unfold n; ring, Function.iterate_mul]
  exact Function.iterate_fixed (per v) (3*a)

end NutStrip

theorem OMA.solution : type_of% @OMA.S_nut_fullerenes_every_even_frustration.main := by
  intro k hk h N
  obtain ⟨r,rfl⟩ := hk
  obtain ⟨s,hs,hn,hp⟩ := NutStrip.family r (by omega) N
  refine ⟨NutStrip.Node, s.graph, s.order_bound N hn, s.fullerene, s.nut hp, ?_⟩
  rw [s.frustration, hs, two_mul]
