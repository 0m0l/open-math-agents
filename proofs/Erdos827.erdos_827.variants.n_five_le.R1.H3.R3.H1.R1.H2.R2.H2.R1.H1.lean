import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2_H2_R1
import Mathlib

namespace Hyperbola827

private noncomputable def f (x : ℝ) := x + x⁻¹

private noncomputable def s (a b c : ℝ) := f a + f b + f c + f (a*b*c)

private lemma inc {x y : ℝ} (hx : 1 ≤ x) (h : x < y) : f x < f y := by
  have hxy : 1 < x*y := by nlinarith
  have xp : 0 < x := by linarith
  have yp : 0 < y := xp.trans h
  have hh := mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
  unfold f
  field_simp
  nlinarith

private lemma mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : f x ≤ f y := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (inc hx lt).le

private lemma grow {a b c d x : ℝ} (ha : 1 ≤ a) (ab : a < b) (bc : b < c)
    (cd : c < d) (hx : 1 ≤ x) (eq : s a d x = s b c x) : a*d < b*c := by
  by_contra! h
  have pa : 0 < a := by linarith
  have pb := pa.trans ab
  have pc := pb.trans bc
  have pd := pc.trans cd
  have delta : b-a < d-c := by
    apply lt_of_mul_lt_mul_left _ pa.le
    nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))]
  have dif (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      f v - f u = (v-u)*(1-(u*v)⁻¹) := by
    unfold f
    field_simp
    ring
  have cmp : f b - f a < f d - f c := by
    rw [dif a b pa pb, dif c d pc pd]
    have gt : 1 < a*b := by nlinarith
    have le : a*b ≤ c*d := (mul_le_mul (ab.trans bc).le (bc.trans cd).le pb.le pc.le)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right delta
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ gt)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ((inv_le_inv₀ (mul_pos pc pd) (mul_pos pa pb)).mpr le) 1) (sub_nonneg.mpr cd.le))
  have hprod := mono (show 1 ≤ b*c*x from one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hx)
    (mul_le_mul_of_nonneg_right h (by linarith))
  unfold s at eq
  linarith

-- For a fixed quadruple the outer-minus-inner score decreases after a tie.
private lemma after {a b c d x y : ℝ} (ha : 1 ≤ a) (ab : a < b) (bc : b < c)
    (cd : c < d) (hx : 1 ≤ x) (eq : s a d x = s b c x) (xy : x < y) :
    s a d y < s b c y := by
  have h := grow ha ab bc cd hx eq
  have pa : 0 < a := by linarith
  have pd := pa.trans (ab.trans (bc.trans cd))
  have px : 0 < x := by linarith
  have h1 := mul_pos (sub_pos.mpr h) (sub_pos.mpr xy)
  have h2 := mul_pos (sub_pos.mpr ((inv_lt_inv₀ ((mul_pos pa pd).trans h) (mul_pos pa pd)).mpr h))
    (sub_pos.mpr ((inv_lt_inv₀ (px.trans xy) px).mpr xy))
  unfold s at *
  unfold f at eq ⊢
  simp only [mul_inv_rev] at eq h2 ⊢
  linarith

private lemma smono {a b c d e g : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ad : a ≤ d) (be : b ≤ e) (cg : c ≤ g) (lt : a < d ∨ b < e ∨ c < g) :
    s a b c < s d e g := by
  have ab := one_le_mul_of_one_le_of_one_le ha hb
  have hp := mono (one_le_mul_of_one_le_of_one_le ab hc)
    (mul_le_mul (mul_le_mul ad be (by linarith) (by linarith)) cg (by linarith)
      (mul_nonneg (by linarith) (by linarith)))
  have h1 := mono ha ad
  have h2 := mono hb be
  have h3 := mono hc cg
  unfold s
  rcases lt with h | h | h
  · linarith [inc ha h]
  · linarith [inc hb h]
  · linarith [inc hc h]

private abbrev Pt := Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7

private def bad (v : Fin 7 → ℝ) (p : Pt) : Prop :=
  let (a,b,c,d,x) := p
  a < b ∧ b < c ∧ c < d ∧ s (v a) (v d) (v x) = s (v b) (v c) (v x)

private abbrev below (p q : Pt) : Prop :=
  p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2.1 ≤ p.2.2.1 ∧ p.2.2.2.1 ≤ q.2.2.2.1 ∧
  q.2.2.2.2 ≤ p.2.2.2.2 ∧ p ≠ q

private lemma exclude {v : Fin 7 → ℝ} (hv : StrictMono v) (one : ∀ i, 1 ≤ v i)
    {p q : Pt} (hp : bad v p) (hq : bad v q) (hl : below p q) : False := by
  obtain ⟨a,b,c,d,x⟩ := p
  obtain ⟨e,g,h,i,y⟩ := q
  change a ≤ e ∧ g ≤ b ∧ h ≤ c ∧ d ≤ i ∧ y ≤ x ∧ (a,b,c,d,x) ≠ (e,g,h,i,y) at hl
  obtain ⟨ae,gb,hc,di,yx,ne⟩ := hl
  obtain ⟨ab,bc,cd,hp⟩ := hp
  obtain ⟨eg,gh,hi,hq⟩ := hq
  have hm := hv.monotone
  have weak (u w r t : Fin 7) (huw : u ≤ w) (hrt : r ≤ t) :
      s (v u) (v r) (v x) ≤ s (v w) (v t) (v x) := by
    rcases huw.eq_or_lt with rfl | l
    · rcases hrt.eq_or_lt with rfl | l
      · exact le_rfl
      · exact (smono (one u) (one r) (one x) le_rfl (hm l.le) le_rfl (.inr (.inl (hv l)))).le
    · exact (smono (one u) (one r) (one x) (hm l.le) (hm hrt) le_rfl (.inl (hv l))).le
  have lo := weak a e d i ae di
  have up := weak g b h c gb hc
  rcases yx.eq_or_lt with rfl | lt
  · have eq1 : a = e ∧ d = i := by
      by_contra hn
      have l : a < e ∨ d < i := by omega
      have := smono (one a) (one d) (one y) (hm ae) (hm di) le_rfl
        (l.imp (fun t => hv t) (fun t => Or.inl (hv t)))
      linarith
    have eq2 : g = b ∧ h = c := by
      by_contra hn
      have l : g < b ∨ h < c := by omega
      have := smono (one g) (one h) (one y) (hm gb) (hm hc) le_rfl
        (l.imp (fun t => hv t) (fun t => Or.inl (hv t)))
      linarith
    exact ne (by rw [eq1.1, eq1.2, eq2.1, eq2.2])
  · have := after (one e) (hv eg) (hv gh) (hv hi) (one y) hq (hv lt)
    linarith

private def rest : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(1,2,3,4),(0,2,3,4),(0,1,3,4),(0,1,2,4),(0,1,2,3)]

private def pick (J : Fin 5 → Fin 7) (x : Fin 5) : Pt :=
  let r := rest x
  (J r.1, J r.2.1, J r.2.2.1, J r.2.2.2, J x)

private abbrev precedes (i j k u v w : Fin 5) : Prop :=
  i ≤ u ∧ j ≤ v ∧ k ≤ w ∧ (i < u ∨ j < v ∨ k < w)

private abbrev same (i j k a b x : Fin 5) : Prop :=
  (i=a ∧ j=b ∧ k=x) ∨ (i=a ∧ j=x ∧ k=b) ∨ (i=x ∧ j=a ∧ k=b)

private abbrev cross (i j k u v w : Fin 5) : Prop :=
  ∃ x : Fin 5, same i j k (rest x).1 (rest x).2.2.2 x ∧
    same u v w (rest x).2.1 (rest x).2.2.1 x

-- Of the ten triples, a pair which cannot be compared coordinatewise
-- shares exactly one index and pairs the outer two against the inner two.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
private theorem cases5 : ∀ i j k u v w : Fin 5, i < j → j < k → u < v → v < w →
    (i=u ∧ j=v ∧ k=w) ∨ precedes i j k u v w ∨ precedes u v w i j k ∨
    cross i j k u v w ∨ cross u v w i j k := by
  unfold precedes cross same
  decide +kernel

private lemma reorder (w : Fin 5 → ℝ) {i j k a b x : Fin 5} (h : same i j k a b x) :
    s (w i) (w j) (w k) = s (w a) (w b) (w x) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rfl
  · unfold s
    rw [mul_right_comm (w i)]
    ring
  · unfold s
    rw [mul_assoc (w i), mul_comm (w i)]
    ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
private lemma impossible {v : Fin 7 → ℝ} (hv : StrictMono v) (one : ∀ i, 1 ≤ v i)
    (all : ∀ J : Fin 5 → Fin 7, StrictMono J → ∃ x : Fin 5, bad v (pick J x)) : False := by
  let A : Fin 5 → Fin 7 := ![0,3,4,5,6]
  let B : Fin 5 → Fin 7 := ![0,1,2,3,6]
  let C : Fin 5 → Fin 7 := ![0,2,4,5,6]
  let D : Fin 5 → Fin 7 := ![0,1,2,4,6]
  obtain ⟨a,ha⟩ := all A (by rw [Fin.strictMono_iff_lt_succ]; decide +kernel)
  obtain ⟨b,hb⟩ := all B (by rw [Fin.strictMono_iff_lt_succ]; decide +kernel)
  obtain ⟨c,hc⟩ := all C (by rw [Fin.strictMono_iff_lt_succ]; decide +kernel)
  obtain ⟨d,hd⟩ := all D (by rw [Fin.strictMono_iff_lt_succ]; decide +kernel)
  let clash := fun p q => below p q ∨ below q p
  have check : ∀ i j k l : Fin 5,
      clash (pick A i) (pick B j) ∨ clash (pick A i) (pick C k) ∨
      clash (pick A i) (pick D l) ∨ clash (pick B j) (pick C k) ∨
      clash (pick B j) (pick D l) ∨ clash (pick C k) (pick D l) := by
    dsimp only [clash, below]
    decide +kernel
  have no {p q : Pt} (hp : bad v p) (hq : bad v q) : ¬ clash p q :=
    fun h => h.elim (exclude hv one hp hq) (exclude hv one hq hp)
  exact (check a b c d).elim (no ha hb) fun h => h.elim (no ha hc) fun h =>
    h.elim (no ha hd) fun h => h.elim (no hb hc) fun h => h.elim (no hb hd) (no hc hd)

private lemma formula {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (a*b+1)*(b*c+1)*(c*a+1)/(a*b*c) = s a b c := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have pc : 0 < c := by linarith
  unfold s f
  field_simp
  ring

end Hyperbola827

open Hyperbola827

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R2_H2_R1.H1 := by
  intro v hv h0
  have one (i : Fin 7) : 1 ≤ v i := h0.trans (hv.monotone (Fin.zero_le i))
  by_contra fail
  apply impossible hv one
  intro J hJ
  by_contra clean
  apply fail
  refine ⟨J, hJ, ?_⟩
  let w := fun i => v (J i)
  have hw : StrictMono w := hv.comp hJ
  have hw1 (i) : 1 ≤ w i := one _
  have lt {i j k u r t : Fin 5} (h : precedes i j k u r t) :
      s (w i) (w j) (w k) < s (w u) (w r) (w t) := by
    obtain ⟨hi,hj,hk,hl⟩ := h
    apply smono (hw1 i) (hw1 j) (hw1 k) (hw.monotone hi) (hw.monotone hj) (hw.monotone hk)
    exact hl.imp (fun a => hw a) (Or.imp (fun b => hw b) (fun c => hw c))
  have no {i j k u r t : Fin 5} (h : cross i j k u r t)
      (he : s (w i) (w j) (w k) = s (w u) (w r) (w t)) : False := by
    obtain ⟨x,hx,hy⟩ := h
    have sorted : ∀ z : Fin 5, (rest z).1 < (rest z).2.1 ∧
        (rest z).2.1 < (rest z).2.2.1 ∧ (rest z).2.2.1 < (rest z).2.2.2 := by
      decide +kernel
    obtain ⟨h1,h2,h3⟩ := sorted x
    exact clean ⟨x, hJ h1, hJ h2, hJ h3, (reorder w hx).symm.trans (he.trans (reorder w hy))⟩
  intro _ _ i j k u r t ij jk ur rt he
  change (w i*w j+1)*(w j*w k+1)*(w k*w i+1)/(w i*w j*w k) =
    (w u*w r+1)*(w r*w t+1)*(w t*w u+1)/(w u*w r*w t) at he
  rw [formula (hw1 i) (hw1 j) (hw1 k), formula (hw1 u) (hw1 r) (hw1 t)] at he
  rcases cases5 i j k u r t ij jk ur rt with h | h | h | h | h
  · exact h
  · exact ((lt h).ne he).elim
  · exact ((lt h).ne he.symm).elim
  · exact (no h he).elim
  · exact (no h he.symm).elim
