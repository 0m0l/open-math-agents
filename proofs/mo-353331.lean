import OMAStatements.S_mo_353331
import Mathlib

-- Problem: mo-353331
-- Upstream: https://mathoverflow.net/questions/353331
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_353331
open OMA.S_mo_353331 Cardinal Ordinal Order

abbrev O := Ordinal.{0}
abbrev W := Set.Iio omega1

lemma nextLt {a : O} (h : a < omega1) : succ a < omega1 :=
  (isSuccLimit_omega 1).succ_lt h

lemma tail (a : O) (ha : a < omega1) : OMA.S_mo_353331.IsClub (Set.Ioo a omega1) := by
  refine ⟨fun _ h => h.2, fun b hb => ?_, ?_⟩
  · have h := lt_succ (max a b)
    exact ⟨_, ⟨(le_max_left _ _).trans_lt h, nextLt (max_lt ha hb)⟩,
      (le_max_right _ _).trans_lt h⟩
  · rintro b hb ⟨c,hc,h⟩ _
    exact ⟨hc.1.trans h,hb⟩

lemma climb (F : W → W) (h : ∀ i : W, i.val < (F i).val) (a : W) :
    ∃ b < omega1, (a : O) < b ∧ ∀ x < b, ∃ i : W, x < i.val ∧ (F i).val < b := by
  let u : ℕ → W := fun n => F^[n] a
  let v : ℕ → O := fun n => (u n).val
  have step (n : ℕ) : v (n+1) = (F (u n)).val := by
    simp [v,u,Function.iterate_succ_apply']
  have below (n : ℕ) : v n < ⨆ m, v m :=
    (h (u n)).trans_le ((step n).ge.trans (Ordinal.le_iSup v (n+1)))
  refine ⟨_, iSup_lt_omega_one (f := v) (fun n => (u n).property), below 0, fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hx
  exact ⟨u n, hn, (step n).ge.trans_lt (below (n+1))⟩

lemma clubs (C : ℕ → Set O) (h : ∀ n, OMA.S_mo_353331.IsClub (C n)) : OMA.S_mo_353331.IsClub (⋂ n, C n) := by
  refine ⟨fun x hx => (h 0).1 x (Set.mem_iInter.mp hx 0), ?_, ?_⟩
  · intro a ha
    choose g hg gt using fun (i : W) n => (h n).2.1 i i.property
    let F : W → W := fun i => ⟨⨆ n, g i n, iSup_lt_omega_one (fun n => (h n).1 _ (hg i n))⟩
    have le (i : W) n : g i n ≤ (F i).val := Ordinal.le_iSup (g i) n
    obtain ⟨b,hb,ab,H⟩ := climb F (fun i => (gt i 0).trans_le (le i 0)) ⟨a,ha⟩
    refine ⟨b,Set.mem_iInter.mpr (fun n => ?_),ab⟩
    have co (x : O) (hx : x < b) : ∃ y ∈ C n, x < y ∧ y < b := by
      obtain ⟨i,hi,fi⟩ := H x hx
      exact ⟨_,hg i n,hi.trans (gt i n),(le i n).trans_lt fi⟩
    obtain ⟨y,hy,_,yb⟩ := co a ab
    exact (h n).2.2 b hb ⟨y,hy,yb⟩ co
  · rintro b hb ⟨y,hy,yb⟩ H
    refine Set.mem_iInter.mpr fun n => (h n).2.2 b hb ⟨y,Set.mem_iInter.mp hy n,yb⟩ ?_
    intro x hx
    obtain ⟨z,hz,hxz⟩ := H x hx
    exact ⟨z,Set.mem_iInter.mp hz n,hxz⟩

def closed (f : O → O → O) : Set O :=
  {b | b < omega1 ∧ ∀ x < b, ∀ y < b, f x y < b}

lemma closure (f : O → O → O) (hf : ∀ x < omega1, ∀ y < omega1, f x y < omega1) :
    OMA.S_mo_353331.IsClub (closed f) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro a ha
    have cnt (i : W) : Countable (Set.Iio (succ i.val)) := by
      rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, lift_le_aleph0, ← lt_aleph_one_iff,
        ← Cardinal.lt_ord, ord_aleph]
      exact nextLt i.property
    let D (i : W) := Set.Iio (succ i.val)
    let g (i : W) (p : D i × D i) := f p.1 p.2
    have bound (i : W) : (⨆ p, g i p) < omega1 := by
      let : Countable (D i) := cnt i
      exact iSup_lt_omega_one fun p => hf _ (lt_trans p.1.property (nextLt i.property))
        _ (lt_trans p.2.property (nextLt i.property))
    let F : W → W := fun i => ⟨max (succ i.val) (⨆ p, g i p),
      max_lt (nextLt i.property) (bound i)⟩
    obtain ⟨b,hb,ab,H⟩ := climb F (fun i => (lt_succ i.val).trans_le (le_max_left _ _)) ⟨a,ha⟩
    refine ⟨b,⟨hb,?_⟩,ab⟩
    intro x hx y hy
    obtain ⟨i,hi,fi⟩ := H _ (max_lt hx hy)
    let p : D i × D i := (⟨x,(max_lt_iff.mp hi).1.trans (lt_succ _)⟩,
      ⟨y,(max_lt_iff.mp hi).2.trans (lt_succ _)⟩)
    let : Countable (D i) := cnt i
    exact (Ordinal.le_iSup (g i) p).trans_lt ((le_max_right _ _).trans_lt fi)
  · intro b hb _ H
    refine ⟨hb, fun x hx y hy => ?_⟩
    obtain ⟨z,hz,h,zlt⟩ := H _ (max_lt hx hy)
    exact (hz.2 x (max_lt_iff.mp h).1 y (max_lt_iff.mp h).2).trans zlt

lemma meet {C D : Set O} (h : OMA.S_mo_353331.IsClub C) (k : OMA.S_mo_353331.IsClub D) :
    OMA.S_mo_353331.IsClub (C ∩ D) := by
  let E : ℕ → Set O := fun n => if n = 0 then C else D
  have he : C ∩ D = ⋂ n, E n := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun hx n => by unfold E; split; exact hx.1; exact hx.2, fun hx => ⟨hx 0,hx 1⟩⟩
  rw [he]
  exact clubs E (fun n => by unfold E; split; exact h; exact k)

lemma pairExists : ∃ p : O → O → O, (∀ x < omega1, ∀ y < omega1, p x y < omega1) ∧
    ∀ x < omega1, ∀ y < omega1, ∀ u < omega1, ∀ v < omega1,
      p x y = p u v → x = u ∧ y = v := by
  classical
  have le : #(W × W) ≤ #W := by simp [mk_prod]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  let p (x y : O) := if h : x < omega1 ∧ y < omega1 then
    (e (⟨x,h.1⟩,⟨y,h.2⟩)).val else 0
  refine ⟨p,fun x hx y hy => ?_,fun x hx y hy u hu v hv eq => ?_⟩
  · rw [show p x y = _ from dif_pos (And.intro hx hy)]
    exact Subtype.property _
  · simp only [p,dif_pos (And.intro hx hy),dif_pos (And.intro hu hv)] at eq
    have H := e.injective (Subtype.ext eq)
    exact ⟨congrArg (fun z : W × W => z.1.val) H,congrArg (fun z : W × W => z.2.val) H⟩

lemma ch : Diamond → continuum.{0} = aleph.{0} 1 := by
  rintro ⟨A,_,guess⟩
  have ex (X : Set ℕ) : ∃ i : W, ∀ n : ℕ, n ∈ X ↔ (n : O) ∈ A i := by
    let Y := (fun n : ℕ => (n : O)) '' X
    have sub : Y ⊆ W := by
      rintro _ ⟨n,_,rfl⟩
      exact (natCast_lt_omega0 n).trans omega0_lt_omega_one
    obtain ⟨b,hb,hb',eq⟩ := guess Y sub _ (tail _ omega0_lt_omega_one)
    refine ⟨⟨b,hb'⟩,fun n => ?_⟩
    change n ∈ X ↔ (n : O) ∈ A b
    rw [← eq,Set.mem_inter_iff]
    exact ⟨fun hn => ⟨⟨n,hn,rfl⟩,(natCast_lt_omega0 n).trans hb.1⟩,
      fun ⟨⟨m,hm,e⟩,_⟩ => (Nat.cast_injective e : m = n) ▸ hm⟩
  choose g hg using ex
  have inj : Function.Injective (fun x : ULift.{1} (Set ℕ) => g x.down) := by
    rintro ⟨x⟩ ⟨y⟩ (eq : g x = g y)
    congr 1
    ext n
    rw [hg x, hg y, eq]
  have le := mk_le_of_injective inj
  rw [mk_uLift,mk_set,mk_nat,two_power_aleph0,W,Cardinal.mk_Iio_ordinal,omega1,
    card_omega,Cardinal.lift_le] at le
  exact le.antisymm aleph_one_le_continuum

lemma kunen : Diamond ↔ DiamondMinus := by
  constructor
  · rintro ⟨A,hA,h⟩
    refine ⟨fun a _ => A a,fun a ha _ => hA a ha,fun X hx C hc => ?_⟩
    obtain ⟨a,ha,ha',eq⟩ := h X hx C hc
    exact ⟨a,ha,ha',0,eq⟩
  rintro ⟨B,_,guess⟩
  obtain ⟨p,hp,inj⟩ := pairExists
  let A (n : ℕ) (a : O) := {x | x < a ∧ p n x ∈ B a n}
  by_contra bad
  have fail (n : ℕ) : ∃ X : Set O, X ⊆ W ∧ ∃ C : Set O, OMA.S_mo_353331.IsClub C ∧
      ∀ a ∈ C, a < omega1 → X ∩ Set.Iio a ≠ A n a := by
    by_contra! h
    refine bad ⟨A n,fun _ _ _ hx => hx.1,fun X hx C hc => ?_⟩
    obtain ⟨a,ha,ha',eq⟩ := h X hx C hc
    exact ⟨a,ha,ha',eq⟩
  choose X sub C hc failC using fail
  let Y : Set O := {z | ∃ n : ℕ, ∃ x ∈ X n, p n x = z}
  have hn (n : ℕ) : (n : O) < omega1 := (natCast_lt_omega0 n).trans omega0_lt_omega_one
  have sy : Y ⊆ W := by
    rintro _ ⟨n,x,hx,rfl⟩
    exact hp _ (hn n) _ (sub n hx)
  obtain ⟨a,⟨ca,pa,ta⟩,ha,n,eq⟩ := guess Y sy _
    (meet (clubs C hc) (meet (closure p hp) (tail _ omega0_lt_omega_one)))
  apply failC n a (Set.mem_iInter.mp ca n) ha
  ext x
  change x ∈ X n ∧ x < a ↔ x < a ∧ p n x ∈ B a n
  rw [← eq]
  constructor
  · rintro ⟨hx,xa⟩
    exact ⟨xa,⟨n,x,hx,rfl⟩,pa.2 _ ((natCast_lt_omega0 n).trans ta.1) x xa⟩
  · rintro ⟨xa,⟨m,y,hy,e⟩,_⟩
    obtain ⟨em,rfl⟩ := inj _ (hn m) _ (sub m hy) _ (hn n) _ (xa.trans ha) e
    obtain rfl := (Nat.cast_injective em : m = n)
    exact ⟨hy,xa⟩

lemma functions : Diamond ↔ DiamondFunc := by
  classical
  constructor
  · rintro ⟨A,_,guess⟩
    obtain ⟨p,hp,inj⟩ := pairExists
    let G (a x : O) := Classical.epsilon (fun y : O => y < omega1 ∧ p x y ∈ A a)
    refine ⟨G,fun f hf C hc => ?_⟩
    let Y : Set O := {z | ∃ x < omega1, p x (f x) = z}
    have sub : Y ⊆ W := by
      rintro _ ⟨x,hx,rfl⟩
      exact hp x hx _ (hf x hx)
    obtain ⟨a,⟨ca,pa,fa⟩,ha,eq⟩ := guess Y sub _
      (meet hc (meet (closure p hp) (closure (fun x _ => f x) (fun x hx _ _ => hf x hx))))
    refine ⟨a,ca,ha,fun x hx => ?_⟩
    have xw := hx.trans ha
    have ex : ∃ y < omega1, p x y ∈ A a := by
      rw [← eq]
      exact ⟨f x,hf x xw,⟨x,xw,rfl⟩,pa.2 x hx _ (fa.2 x hx x hx)⟩
    have spec : G a x < omega1 ∧ p x (G a x) ∈ A a := Classical.epsilon_spec ex
    rw [← eq] at spec
    obtain ⟨hy,⟨z,hz,e⟩,_⟩ := spec
    obtain ⟨rfl,h⟩ := inj z hz _ (hf z hz) x xw _ hy e
    exact h
  · rintro ⟨G,guess⟩
    refine ⟨fun a => {x | x < a ∧ G a x = 1},fun _ _ _ h => h.1,fun X _ C hc => ?_⟩
    let f (x : O) : O := if x ∈ X then 1 else 0
    have hf (x : O) (_ : x < omega1) : f x < omega1 := by
      unfold f
      split
      · simpa using (natCast_lt_omega0 1).trans omega0_lt_omega_one
      · simpa using (natCast_lt_omega0 0).trans omega0_lt_omega_one
    obtain ⟨a,ca,ha,h⟩ := guess f hf C hc
    refine ⟨a,ca,ha,?_⟩
    ext x
    change x ∈ X ∧ x < a ↔ x < a ∧ G a x = 1
    by_cases hx : x < a
    · simp [← h x hx,f,hx]
    · simp [hx]

end OMA.Aux_mo_353331

theorem OMA.solution : type_of% @OMA.S_mo_353331.main := by
  exact ⟨OMA.Aux_mo_353331.tail, OMA.Aux_mo_353331.clubs, OMA.Aux_mo_353331.ch,
    OMA.Aux_mo_353331.kunen, OMA.Aux_mo_353331.functions⟩
