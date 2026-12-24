import OMAStatements.S_mo_35309
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.Subring.Basic

open OMA.S_mo_35309
namespace Kun

variable {R A B P : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  {i : R → A} {j : R → B} {u : A → P} {v : B → P}
  {M N T K : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T] [AddCommGroup K]

lemma neg {f : M → N} (h : IsAddHom f) (x : M) : f (-x) = -f x :=
  (AddMonoidHom.mk' f h).map_neg x

lemma zero {f : M → N} (h : IsAddHom f) : f 0 = 0 :=
  (AddMonoidHom.mk' f h).map_zero

lemma restrict {s : P → M → M} (h : IsModuleAction s) (g : IsRingHom u) :
    IsModuleAction (fun a => s (u a)) := by
  exact ⟨by dsimp only; rw [g.1]; exact h.1, fun a b => by dsimp only; rw [g.2.2]; exact h.2.1 _ _,
    fun a b => by dsimp only; rw [g.2.1]; exact h.2.2.1 _ _, fun a => h.2.2.2 _⟩

def rep {s : A → M → M} (h : IsModuleAction s) (a : A) : AddMonoid.End M :=
  AddMonoidHom.mk' (s a) (h.2.2.2 a)

lemma ringRep {s : A → M → M} (h : IsModuleAction s) : IsRingHom (rep h) :=
  ⟨AddMonoidHom.ext h.1, fun a b => AddMonoidHom.ext (h.2.2.1 a b),
    fun a b => AddMonoidHom.ext (h.2.1 a b)⟩

lemma extend (H : IsRingPushout i j u v) {s : A → M → M} {t : B → M → M}
    (hs : IsModuleAction s) (ht : IsModuleAction t)
    (e : ∀ r m, s (i r) m = t (j r) m)
    (c : ∀ a b m, s a (t b m) = t b (s a m)) :
    ∃ w : P → M → M, (IsModuleAction w ∧ (∀ a m, w (u a) m = s a m) ∧
      (∀ b m, w (v b) m = t b m)) ∧
      ∀ z : P → M → M, IsModuleAction z → (∀ a m, z (u a) m = s a m) →
        (∀ b m, z (v b) m = t b m) → ∀ p m, z p m = w p m := by
  obtain ⟨w, ⟨hw, ha, hb⟩, uniq⟩ := H.2.2.2.2.2 (AddMonoid.End M)
    _ _ (ringRep hs) (ringRep ht) (fun r => AddMonoidHom.ext (e r))
      (fun a b => AddMonoidHom.ext (c a b))
  refine ⟨fun p => w p, ⟨⟨?_, ?_, ?_, fun p => map_add (w p)⟩, ?_, ?_⟩, ?_⟩
  · intro m
    dsimp only
    rw [hw.1]
    rfl
  · intro p q m
    dsimp only
    rw [hw.2.2]
    rfl
  · intro p q m
    dsimp only
    rw [hw.2.1]
    rfl
  · intro a m
    dsimp only
    rw [ha]
    rfl
  · intro b m
    dsimp only
    rw [hb]
    rfl
  · intro z hz za zb p m
    dsimp only
    rw [← uniq _ (ringRep hz) (fun a => AddMonoidHom.ext (za a))
      (fun b => AddMonoidHom.ext (zb b)) p]
    rfl

lemma generate (H : IsRingPushout i j u v) (S : Subring P)
    (a : ∀ x, u x ∈ S) (b : ∀ y, v y ∈ S) (p : P) : p ∈ S := by
  obtain ⟨_, _, hu, hv, eq, lift⟩ := H
  obtain ⟨w, ⟨hw, wa, wb⟩, _⟩ := lift S (fun x => ⟨u x, a x⟩) (fun y => ⟨v y, b y⟩)
    ⟨Subtype.ext hu.1, fun x y => Subtype.ext (hu.2.1 x y), fun x y => Subtype.ext (hu.2.2 x y)⟩
    ⟨Subtype.ext hv.1, fun x y => Subtype.ext (hv.2.1 x y), fun x y => Subtype.ext (hv.2.2 x y)⟩
    (fun r => Subtype.ext (eq r)) (fun _ _ => mul_comm _ _)
  obtain ⟨z, _, uniq⟩ := lift P u v hu hv eq (fun _ _ => mul_comm _ _)
  have he := uniq (fun x => (w x).val)
    ⟨congrArg Subtype.val hw.1, fun x y => congrArg Subtype.val (hw.2.1 x y),
      fun x y => congrArg Subtype.val (hw.2.2 x y)⟩
    (fun x => congrArg Subtype.val (wa x)) (fun y => congrArg Subtype.val (wb y)) p
  have hp := uniq (fun x => x) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => rfl) (fun _ => rfl) p
  exact (he.trans hp.symm) ▸ (w p).property

lemma linear (H : IsRingPushout i j u v) {s : P → M → M} {t : P → N → N}
    (hs : IsModuleAction s) (ht : IsModuleAction t) {f : M → N} (hf : IsAddHom f)
    (a : ∀ x m, f (s (u x) m) = t (u x) (f m))
    (b : ∀ y m, f (s (v y) m) = t (v y) (f m)) : IsLinearMap s t f := by
  have sm (m : M) : IsAddHom (fun p => s p m) := fun x y => hs.2.2.1 x y m
  have tn (n : N) : IsAddHom (fun p => t p n) := fun x y => ht.2.2.1 x y n
  let S : Subring P := {
    carrier := {p | ∀ m, f (s p m) = t p (f m)}
    one_mem' := fun m => by rw [hs.1, ht.1]
    zero_mem' := fun m => by rw [show s 0 m = 0 from zero (sm m), zero hf,
      show t 0 (f m) = 0 from zero (tn _)]
    add_mem' := fun {x y} hx hy m => by rw [hs.2.2.1, hf, hx m, hy m, ht.2.2.1]
    mul_mem' := fun {x y} hx hy m => by rw [hs.2.1, hx _, hy m, ht.2.1]
    neg_mem' := fun {x} hx m => by
      rw [show s (-x) m = -s x m from neg (sm m) x, neg hf, hx m,
        show t (-x) (f m) = -t x (f m) from neg (tn _) x] }
  exact ⟨hf, fun p => generate H S a b p⟩

lemma extT {s : R → M → M} {t : R → N → N} {q : M → N → T}
    (Q : IsRTensorProduct s t q) {f g : T → K} (hf : IsAddHom f) (hg : IsAddHom g)
    (e : ∀ m n, f (q m n) = g (q m n)) : ∀ x, f x = g x := by
  obtain ⟨_, _, h⟩ := Q.2 K (fun m n => g (q m n))
    ⟨fun x y n => by dsimp only; rw [Q.1.1, hg], fun m x y => by dsimp only; rw [Q.1.2.1, hg],
      fun r m n => by dsimp only; rw [Q.1.2.2]⟩
  exact fun x => (h f hf e x).trans (h g hg (fun _ _ => rfl) x).symm

lemma comp {f : N → K} {g : M → N} (hf : IsAddHom f) (hg : IsAddHom g) :
    IsAddHom (fun x => f (g x)) := fun x y => by dsimp only; rw [hg, hf]

lemma plus {f g : M → N} (hf : IsAddHom f) (hg : IsAddHom g) :
    IsAddHom (fun x => f x + g x) := fun x y => by dsimp only; rw [hf, hg, add_add_add_comm]

lemma comm {s : A → M → M} (h : IsModuleAction s) (a b : A) (m : M) :
    s a (s b m) = s b (s a m) := by rw [← h.2.1, mul_comm, h.2.1]

end Kun
open Kun

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_35309.main := by
  intro R A B P _ _ _ _ i j u v H
  refine ⟨⟨fun _ _ _ _ => Kun.extend H, ?_⟩, ?_, ?_⟩
  · intro M _ w hw
    exact ⟨Kun.restrict hw H.2.2.1, Kun.restrict hw H.2.2.2.1,
      fun r m => by rw [H.2.2.2.2.1], fun a b => Kun.comm hw _ _⟩
  · intro M N _ _ s t f hs ht
    exact ⟨fun h => ⟨⟨h.1, fun a => h.2 (u a)⟩, ⟨h.1, fun b => h.2 (v b)⟩⟩,
      fun h => Kun.linear H hs ht h.1.1 h.1.2 h.2.2⟩
  intro M N T _ _ _ s t q hs ht Q
  have bal : ∀ r m n, q (s (i r) m) n = q m (t (j r) n) := Q.1.2.2
  have left (a : A) := Q.2 T (fun m n => q (s a m) n)
    ⟨fun x y n => by dsimp only; rw [hs.2.2.2, Q.1.1],
      fun m x y => Q.1.2.1 _ _ _,
      fun r m n => by dsimp only; rw [Kun.comm hs a, bal]⟩
  have right (b : B) := Q.2 T (fun m n => q m (t b n))
    ⟨fun x y n => Q.1.1 _ _ _, fun m x y => by dsimp only; rw [ht.2.2.2, Q.1.2.1],
      fun r m n => by dsimp only; rw [bal, Kun.comm ht b]⟩
  choose l hl using left
  choose k hk using right
  have la (a) := (hl a).1.1
  have ka (b) := (hk b).1.1
  have L (a m n) : l a (q m n) = q (s a m) n := (hl a).1.2 m n
  have D (b m n) : k b (q m n) = q m (t b n) := (hk b).1.2 m n
  have idT : IsAddHom (fun x : T => x) := fun _ _ => rfl
  have ml : IsModuleAction l :=
    ⟨extT Q (la 1) idT (by intros; rw [L, hs.1]),
      fun a b => extT Q (la _) (Kun.comp (la a) (la b))
        (by intros; simp only [L, hs.2.1]),
      fun a b => extT Q (la _) (plus (la a) (la b))
        (by intros; simp only [L, hs.2.2.1, Q.1.1]), la⟩
  have mkT : IsModuleAction k :=
    ⟨extT Q (ka 1) idT (by intros; rw [D, ht.1]),
      fun a b => extT Q (ka _) (Kun.comp (ka a) (ka b))
        (by intros; simp only [D, ht.2.1]),
      fun a b => extT Q (ka _) (plus (ka a) (ka b))
        (by intros; simp only [D, ht.2.2.1, Q.1.2.1]), ka⟩
  obtain ⟨w, ⟨hw, wl, wk⟩, uniq⟩ := Kun.extend H ml mkT
    (fun r => extT Q (la _) (ka _) (by intros; rw [L, D, bal]))
    (fun a b => extT Q (Kun.comp (la a) (ka b)) (Kun.comp (ka b) (la a))
      (by intros; simp only [L, D]))
  have wa (a m n) := (wl a (q m n)).trans (L a m n)
  have wb (b m n) := (wk b (q m n)).trans (D b m n)
  refine ⟨w, ⟨hw, wa, wb⟩, ?_, ?_⟩
  · intro z hz za zb
    exact uniq z hz (fun a => extT Q (hz.2.2.2 _) (la a)
      (fun m n => (za a m n).trans (L a m n).symm))
      (fun b => extT Q (hz.2.2.2 _) (ka b)
        (fun m n => (zb b m n).trans (D b m n).symm))
  have lift (K : Type) [AddCommGroup K] (z : P → K → K) (hz : IsModuleAction z)
      (g : M → N → K) (gn : ∀ m, IsLinearMap t (fun b => z (v b)) (g m))
      (gm : ∀ x y n, g (x + y) n = g x n + g y n)
      (ga : ∀ a m n, g (s a m) n = z (u a) (g m n)) :
      ∃ h : T → K, (IsLinearMap w z h ∧ ∀ m n, h (q m n) = g m n) ∧
        ∀ h' : T → K, IsLinearMap w z h' → (∀ m n, h' (q m n) = g m n) →
          ∀ x, h' x = h x := by
    have gb (b m n) : g m (t b n) = z (v b) (g m n) := (gn m).2 b n
    obtain ⟨h, ⟨hh, he⟩, hu⟩ := Q.2 K g ⟨gm, fun m => (gn m).1,
      fun r m n => by dsimp only; rw [ga, gb, H.2.2.2.2.1]⟩
    refine ⟨h, ⟨Kun.linear H hw hz hh ?_ ?_, he⟩, fun h' hL => hu h' hL.1⟩
    · intro a
      exact extT Q (Kun.comp hh (hw.2.2.2 (u a))) (Kun.comp (hz.2.2.2 _) hh)
        (by intros; rw [wa, he, he, ga])
    · intro b
      exact extT Q (Kun.comp hh (hw.2.2.2 (v b))) (Kun.comp (hz.2.2.2 _) hh)
        (by intros; rw [wb, he, he, gb])
  constructor
  · intro K _ z hz
    refine ⟨?_, lift K z hz⟩
    intro h hh
    refine ⟨fun m => ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      change h (q m (x + y)) = _
      simp only [Q.1.2.1, hh.1 _ _]
    · intro b n
      change h (q m (t b n)) = z (v b) (h (q m n))
      rw [← wb, hh.2]
    · intros
      rw [Q.1.1, hh.1]
    · intros
      rw [← wa, hh.2]
  intro d e f g hd hf
  obtain ⟨_, ld, le, dd, ee, de⟩ := hd
  obtain ⟨_, lf, lg, ff, gg, fg⟩ := hf
  have pair (x : M → M) (y : N → N) (hx : IsLinearMap s s x)
      (hy : IsLinearMap t t y) :
      ∃ h : T → T, IsLinearMap w w h ∧ ∀ m n, h (q m n) = q (x m) (y n) := by
    suffices h : (∀ m, IsLinearMap t (fun b => w (v b)) (fun n => q (x m) (y n))) ∧
        (∀ m m' n, q (x (m + m')) (y n) = q (x m) (y n) + q (x m') (y n)) ∧
        (∀ a m n, q (x (s a m)) (y n) = w (u a) (q (x m) (y n))) by
      obtain ⟨z, hz, _⟩ := lift T w hw (fun m n => q (x m) (y n)) h.1 h.2.1 h.2.2
      exact ⟨z, hz⟩
    refine ⟨fun m => ⟨?_, ?_⟩, ?_, ?_⟩
    · intro n n'
      dsimp only
      rw [hy.1, Q.1.2.1]
    · intro b n
      change q (x m) (y (t b n)) = w (v b) (q (x m) (y n))
      rw [hy.2, wb]
    · intros
      rw [hx.1, Q.1.1]
    · intros
      rw [hx.2, wa]
  obtain ⟨X, hX, Xq⟩ := pair d (fun n => n) ld ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨Y, hY, Yq⟩ := pair e f le lf
  obtain ⟨E, hE, Eq⟩ := pair e g le lg
  let F (z : T) := X z + Y z
  have hF : IsLinearMap w w F :=
    ⟨plus hX.1 hY.1, fun p z => by unfold F; rw [hX.2, hY.2, hw.2.2.2]⟩
  have Fq (m n) : F (q m n) = q (d m) n + q (e m) (f n) := by
    unfold F
    rw [Xq, Yq]
  have qm (n) : IsAddHom (fun m => q m n) := fun x y => Q.1.1 x y n
  have qz (n) : q 0 n = 0 := Kun.zero (qm n)
  have qn (m n) : q (-m) n = -q m n := Kun.neg (qm n) m
  have nz (m) : q m 0 = 0 := Kun.zero (Q.1.2.1 m)
  have nn (m n) : q m (-n) = -q m n := Kun.neg (Q.1.2.1 m) n
  refine ⟨F, E, ⟨hw, hF, hE, ?_, ?_, ?_⟩, Fq, Eq, ?_⟩
  · have zz : IsAddHom (fun _ : T => (0 : T)) := fun _ _ => (zero_add _).symm
    refine extT Q (Kun.comp hF.1 hF.1) zz ?_
    intro m n
    simp only [Fq, hF.1 _ _, dd, ff, de, qz, nz, qn, zero_add, add_zero, add_neg_cancel]
  · exact extT Q (Kun.comp hE.1 hE.1) idT (by intros; simp only [Eq, ee, gg])
  · have hn : IsAddHom (fun z => -E (F z)) := by
      intro x y
      simp only [hF.1 _ _, hE.1 _ _, neg_add]
    refine extT Q (Kun.comp hF.1 hE.1) hn ?_
    intro m n
    simp only [Eq, Fq, hE.1 _ _, de, fg, qn, nn, neg_add]
  · intro F' E' hF' hE' a b
    exact ⟨extT Q hF' hF.1 (fun m n => (a m n).trans (Fq m n).symm),
      extT Q hE' hE.1 (fun m n => (b m n).trans (Eq m n).symm)⟩
