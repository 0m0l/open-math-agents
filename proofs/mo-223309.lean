import OMAStatements.S_mo_223309
import Mathlib
-- Credit: @pankajarm

namespace X223309H
open OMA.S_mo_223309

variable {R : Type} [CommRing R] {N : Nat} (K : DoubleComplex R N)

theorem cO_id {p : Int} {q : Nat} (h1 : p = p) (h2 : q = q) (x : K.obj p q) :
    castObj K h1 h2 x = x := rfl

theorem cO_cO {p1 p2 p3 : Int} {q1 q2 q3 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (h3 : p2 = p3)
    (h4 : q2 = q3) (x : K.obj p1 q1) :
    castObj K h3 h4 (castObj K h1 h2 x) = castObj K (h1.trans h3) (h2.trans h4) x := by
  subst h1 h2 h3 h4; rfl

theorem cO_add {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x y : K.obj p1 q1) :
    castObj K h1 h2 (x + y) = castObj K h1 h2 x + castObj K h1 h2 y := by
  subst h1 h2; rfl

theorem cO_sub {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x y : K.obj p1 q1) :
    castObj K h1 h2 (x - y) = castObj K h1 h2 x - castObj K h1 h2 y := by
  subst h1 h2; rfl

theorem cO_neg {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x : K.obj p1 q1) :
    castObj K h1 h2 (-x) = -castObj K h1 h2 x := by
  subst h1 h2; rfl

theorem cO_zero {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) :
    castObj K h1 h2 (0 : K.obj p1 q1) = 0 := by
  subst h1 h2; rfl

theorem cO_smul {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (a : R)
    (x : K.obj p1 q1) : castObj K h1 h2 (a • x) = a • castObj K h1 h2 x := by
  subst h1 h2; rfl

theorem cO_zsmul {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (a : Int)
    (x : K.obj p1 q1) : castObj K h1 h2 (a • x) = a • castObj K h1 h2 x := by
  subst h1 h2; rfl

theorem cO_eq_iff {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x : K.obj p1 q1)
    (y : K.obj p2 q2) : castObj K h1 h2 x = y ↔ x = castObj K h1.symm h2.symm y := by
  subst h1 h2; rfl

theorem dh_cO {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x : K.obj p1 q1) :
    K.d_h p2 q2 (castObj K h1 h2 x) = castObj K (by rw [h1]) h2 (K.d_h p1 q1 x) := by
  subst h1 h2; rfl

theorem dv_cO {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2) (h2 : q1 = q2) (x : K.obj p1 q1) :
    K.d_v p2 q2 (castObj K h1 h2 x) = castObj K h1 (by rw [h2]) (K.d_v p1 q1 x) := by
  subst h1 h2; rfl

theorem dhh (p : Int) (q : Nat) (x : K.obj p q) : K.d_h (p + 1) q (K.d_h p q x) = 0 :=
  K.d_h_sq p q x

theorem dvv (p : Int) (q : Nat) (x : K.obj p q) : K.d_v p (q + 1) (K.d_v p q x) = 0 :=
  K.d_v_sq p q x

theorem dTot_zero (r : Int) (x : Tot K r) (h : 0 < N + 1) :
    dTot K r x ⟨0, h⟩ = castObj K (p₂ := r + 1 - ((0 : Nat) : Int)) (by omega) rfl (K.d_h (r - ((0 : Nat) : Int)) 0 (x ⟨0, h⟩)) := by
  unfold dTot; rw [dif_pos rfl]

theorem dTot_succ (r : Int) (x : Tot K r) (m : Nat) (h : m + 1 < N + 1) :
    dTot K r x ⟨m + 1, h⟩ = ((-1 : Int) ^ (m + 1)) •
      castObj K (p₂ := r + 1 - ((m + 1 : Nat) : Int)) (by omega) rfl (K.d_h (r - ((m + 1 : Nat) : Int)) (m + 1) (x ⟨m + 1, h⟩)) +
      castObj K (p₂ := r + 1 - ((m + 1 : Nat) : Int)) (by omega) rfl (K.d_v (r - (m : Int)) m (x ⟨m, by omega⟩)) := by
  unfold dTot; rw [dif_neg (by simp)]; rfl

theorem comm' (p : Int) (q : Nat) (x : K.obj p q) :
    K.d_v (p + 1) q (K.d_h p q x) = K.d_h p (q + 1) (K.d_v p q x) := K.comm p q x

theorem sgn_cancel {M : Type} [AddCommGroup M] (n : Nat) (X : M) :
    (-1 : Int) ^ (n + 1) • X + (-1 : Int) ^ n • X = 0 := by
  rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

theorem dTot_sq (r : Int) (x : Tot K r) : dTot K (r + 1) (dTot K r x) = 0 := by
  funext ⟨q, hq⟩
  rcases q with _ | m
  · rw [dTot_zero, dTot_zero, dh_cO, dhh, cO_zero, cO_zero]; rfl
  · rw [dTot_succ, dTot_succ]
    rcases m with _ | m
    · rw [dTot_zero]
      simp only [cO_cO, cO_add, cO_zsmul, cO_zero, map_add, map_zsmul, dh_cO, dv_cO, dhh, dvv,
        smul_zero, add_zero, zero_add, comm', Pi.zero_apply]
      rw [pow_one, neg_one_smul, neg_add_cancel]
    · rw [dTot_succ]
      simp only [cO_cO, cO_add, cO_zsmul, cO_zero, map_add, map_zsmul, dh_cO, dv_cO, dhh, dvv,
        smul_zero, add_zero, zero_add, comm', Pi.zero_apply]
      rw [sgn_cancel]


theorem dTot_add (r : Int) (x y : Tot K r) : dTot K r (x + y) = dTot K r x + dTot K r y := by
  funext ⟨q, hq⟩
  rcases q with _ | m
  · simp only [dTot_zero, Pi.add_apply, map_add, cO_add]
  · simp only [dTot_succ, Pi.add_apply, map_add, cO_add, smul_add]
    abel

theorem dTot_smul (r : Int) (a : R) (x : Tot K r) : dTot K r (a • x) = a • dTot K r x := by
  funext ⟨q, hq⟩
  rcases q with _ | m
  · simp only [dTot_zero, Pi.smul_apply, map_smul, cO_smul]
  · simp only [dTot_succ, Pi.smul_apply, map_smul, cO_smul, smul_add]
    rw [smul_comm]

def dTotL (r : Int) : Tot K r →ₗ[R] Tot K (r + 1) where
  toFun := dTot K r
  map_add' := dTot_add K r
  map_smul' := dTot_smul K r

theorem dTot_sub (r : Int) (x y : Tot K r) : dTot K r (x - y) = dTot K r x - dTot K r y :=
  map_sub (dTotL K r) x y

theorem dTot_zero' (r : Int) : dTot K r 0 = 0 := map_zero (dTotL K r)

theorem cT_apply {r1 r2 : Int} (h : r1 = r2) (x : Tot K r1) (q : Fin (N + 1)) :
    castTot K h x q = castObj K (by rw [h]) rfl (x q) := by
  subst h; rfl

theorem dTot_cT {r1 r2 : Int} (h : r1 = r2) (x : Tot K r1) :
    dTot K r2 (castTot K h x) = castTot K (by rw [h]) (dTot K r1 x) := by
  subst h; rfl

theorem cT_add {r1 r2 : Int} (h : r1 = r2) (x y : Tot K r1) :
    castTot K h (x + y) = castTot K h x + castTot K h y := by
  subst h; rfl

theorem cT_sub {r1 r2 : Int} (h : r1 = r2) (x y : Tot K r1) :
    castTot K h (x - y) = castTot K h x - castTot K h y := by
  subst h; rfl

theorem cT_smul {r1 r2 : Int} (h : r1 = r2) (a : R) (x : Tot K r1) :
    castTot K h (a • x) = a • castTot K h x := by
  subst h; rfl

theorem cT_zero {r1 r2 : Int} (h : r1 = r2) : castTot K h (0 : Tot K r1) = 0 := by
  subst h; rfl

def sgl (r : Int) (m : Nat) (a : K.obj (r - m) m) : Tot K r := fun q =>
  if h : q.1 = m then castObj K (by rw [h]) h.symm a else 0

theorem sgl_self (r : Int) (m : Nat) (hm : m < N + 1) (a : K.obj (r - m) m) :
    sgl K r m a ⟨m, hm⟩ = a := by
  unfold sgl; rw [dif_pos rfl]; rfl

theorem sgl_ne (r : Int) (m : Nat) (a : K.obj (r - m) m) (q : Fin (N + 1)) (h : q.1 ≠ m) :
    sgl K r m a q = 0 := by
  unfold sgl; rw [dif_neg h]

theorem sgl_add (r : Int) (m : Nat) (a b : K.obj (r - m) m) :
    sgl K r m (a + b) = sgl K r m a + sgl K r m b := by
  funext q
  show _ = sgl K r m a q + sgl K r m b q
  by_cases h : q.1 = m
  · simp only [sgl, dif_pos h, cO_add]
  · simp only [sgl, dif_neg h, add_zero]

theorem dTot_sgl_at (r : Int) (m : Nat) (hm : m < N + 1) (a : K.obj (r - m) m) :
    dTot K r (sgl K r m a) ⟨m, hm⟩ = ((-1 : Int) ^ m) •
      castObj K (p₂ := r + 1 - (m : Int)) (by omega) rfl (K.d_h (r - m) m a) := by
  rcases m with _ | m
  · rw [dTot_zero, sgl_self, pow_zero, one_smul]
  · rw [dTot_succ, sgl_self, sgl_ne K r (m + 1) a ⟨m, by omega⟩ (by simp), map_zero, cO_zero,
      add_zero]

theorem dTot_sgl_next (r : Int) (m : Nat) (hm : m + 1 < N + 1) (a : K.obj (r - m) m) :
    dTot K r (sgl K r m a) ⟨m + 1, hm⟩ =
      castObj K (p₂ := r + 1 - ((m + 1 : Nat) : Int)) (by omega) rfl (K.d_v (r - m) m a) := by
  rw [dTot_succ, sgl_self, sgl_ne K r m a ⟨m + 1, hm⟩ (by simp), map_zero, cO_zero,
    smul_zero, zero_add]

theorem dTot_sgl_far (r : Int) (m : Nat) (a : K.obj (r - m) m) (q : Fin (N + 1))
    (h1 : q.1 ≠ m) (h2 : q.1 ≠ m + 1) : dTot K r (sgl K r m a) q = 0 := by
  rcases q with ⟨_ | q, hq⟩
  · rw [dTot_zero, sgl_ne K r m a _ h1, map_zero, cO_zero]
  · rw [dTot_succ, sgl_ne K r m a _ h1, sgl_ne K r m a ⟨q, by omega⟩ (by simp at h2 ⊢; omega),
      map_zero, map_zero, cO_zero, cO_zero, smul_zero, add_zero]

theorem embedBot_eq (r : Int) (w : K.obj r 0) :
    embedBot K r w = sgl K r 0 (castObj K (by simp) rfl w) := by
  funext q; unfold embedBot sgl; split_ifs <;> simp [cO_cO]


def bd (r : Int) (y : Tot K (r - 1)) : Tot K r := castTot K (by omega) (dTot K (r - 1) y)

theorem dTot_bd (r : Int) (y : Tot K (r - 1)) : dTot K r (bd K r y) = 0 := by
  unfold bd; rw [dTot_cT, dTot_sq, cT_zero]

theorem bd_add (r : Int) (y t : Tot K (r - 1)) : bd K r (y + t) = bd K r y + bd K r t := by
  unfold bd; rw [dTot_add, cT_add]

theorem bd_apply (r : Int) (y : Tot K (r - 1)) (q : Fin (N + 1)) :
    bd K r y q = castObj K (p₂ := r - (q.1 : Int)) (by omega) rfl (dTot K (r - 1) y q) := by
  unfold bd; rw [cT_apply]

def Cyc1 (r : Int) (e : Tot K r) : Prop := ∀ q : Fin (N + 1), 0 < q.1 → dTot K r e q = 0

theorem cyc1_sub_bd (r : Int) (e : Tot K r) (y : Tot K (r - 1)) (h : Cyc1 K r e) :
    Cyc1 K r (e - bd K r y) := by
  intro q hq; rw [dTot_sub, dTot_bd, sub_zero]; exact h q hq

theorem step (hV : VerticalConcentrated K) (r : Int) (e : Tot K r) (hc : Cyc1 K r e) (k : Nat)
    (hk : k + 1 < N) (hz : ∀ q : Fin (N + 1), k + 2 ≤ q.1 → e q = 0) :
    ∃ t : Tot K (r - 1), (∀ q : Fin (N + 1), k + 1 ≤ q.1 → e q = bd K r t q) ∧
      t ⟨N, by omega⟩ = 0 := by
  have h1 := hc ⟨k + 2, by omega⟩ (by simp)
  rw [dTot_succ, hz ⟨k + 2, by omega⟩ le_rfl, map_zero, cO_zero, smul_zero, zero_add] at h1
  have h2 : K.d_v (r - ((k + 1 : Nat) : Int)) (k + 1) (e ⟨k + 1, by omega⟩) = 0 := by
    rw [cO_eq_iff, cO_zero] at h1; exact h1
  obtain ⟨s, hs⟩ := hV (r - ((k + 1 : Nat) : Int)) (k + 1) (by omega) (by omega) _ h2
  refine ⟨sgl K (r - 1) k (castObj K (p₂ := r - 1 - (k : Int)) (by omega) rfl s), ?_, ?_⟩
  · intro q hq
    rw [bd_apply]
    rcases q with ⟨q, hq'⟩
    by_cases hqk : q = k + 1
    · subst hqk
      rw [dTot_sgl_next, dv_cO, cO_cO, cO_cO, ← hs]
      rfl
    · have hq2 : k + 1 ≤ q := hq
      rw [hz ⟨q, hq'⟩ (by show k + 2 ≤ q; omega),
        dTot_sgl_far _ _ _ _ _ (by show q ≠ k; omega) (by show q ≠ k + 1; omega), cO_zero]
  · exact sgl_ne K _ _ _ _ (by simp; omega)

theorem desc (hV : VerticalConcentrated K) (r : Int) : ∀ m : Nat, 1 ≤ m → m ≤ N →
    ∀ (e : Tot K r) (y : Tot K (r - 1)), Cyc1 K r e →
    (∀ q : Fin (N + 1), m ≤ q.1 → e q = bd K r y q) →
    ∃ y' : Tot K (r - 1), (∀ q : Fin (N + 1), 1 ≤ q.1 → e q = bd K r y' q) ∧
      y' ⟨N, by omega⟩ = y ⟨N, by omega⟩ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _ e y _ h; exact ⟨y, h, rfl⟩
  | succ k hk ih =>
    intro hkN e y hc h
    obtain ⟨t, ht, htN⟩ := step K hV r (e - bd K r y) (cyc1_sub_bd K r e y hc) (k - 1)
      (by omega) (by intro q hq; rw [Pi.sub_apply, h q (by omega), sub_self])
    obtain ⟨y', h1, h2⟩ := ih (by omega) e (y + t) hc (by
      intro q hq
      have := ht q (by omega)
      rw [Pi.sub_apply, sub_eq_iff_eq_add] at this
      rw [bd_add, Pi.add_apply]; exact this.trans (add_comm _ _))
    refine ⟨y', h1, ?_⟩
    rw [h2, Pi.add_apply, htN, add_zero]

theorem reduce (hV : VerticalConcentrated K) (hN : 1 ≤ N) (r : Int) (e : Tot K r)
    (hc : Cyc1 K r e) (y : Tot K (r - 1)) (hy : e ⟨N, by omega⟩ = bd K r y ⟨N, by omega⟩) :
    ∃ y' : Tot K (r - 1), y' ⟨N, by omega⟩ = y ⟨N, by omega⟩ ∧
      ∃ b : K.obj (r - ((0 : Nat) : Int)) 0, e = bd K r y' + sgl K r 0 b ∧
        K.d_v _ 0 b = 0 ∧
        dTot K r e ⟨0, by omega⟩ =
          castObj K (p₂ := r + 1 - ((0 : Nat) : Int)) (by omega) rfl (K.d_h _ 0 b) := by
  obtain ⟨y', h1, h2⟩ := desc K hV r N hN le_rfl e y hc (by
    intro q hq
    obtain ⟨qv, hqv⟩ := q
    have : qv = N := by have : N ≤ qv := hq; omega
    subst this; exact hy)
  refine ⟨y', h2, (e - bd K r y') ⟨0, by omega⟩, ?_⟩
  have he : e = bd K r y' + sgl K r 0 ((e - bd K r y') ⟨0, by omega⟩) := by
    rw [← sub_eq_iff_eq_add']
    funext ⟨q, hq⟩
    rcases q with _ | q
    · rw [sgl_self]
    · rw [sgl_ne K _ _ _ _ (by simp), Pi.sub_apply, h1 ⟨q + 1, hq⟩ (by simp), sub_self]
  have hd : dTot K r e = dTot K r (sgl K r 0 ((e - bd K r y') ⟨0, by omega⟩)) := by
    conv_lhs => rw [he]
    rw [dTot_add, dTot_bd, zero_add]
  refine ⟨he, ?_, ?_⟩
  · have := hc ⟨0 + 1, by omega⟩ (by simp)
    rw [hd, dTot_sgl_next, cO_eq_iff, cO_zero] at this
    exact this
  · rw [hd, dTot_sgl_at, pow_zero, one_smul]


theorem bd_sub (r : Int) (y t : Tot K (r - 1)) : bd K r (y - t) = bd K r y - bd K r t := by
  unfold bd; rw [dTot_sub, cT_sub]

theorem dTot_of_bd (r : Int) (y : Tot K (r - 1)) (q : Fin (N + 1)) (h : bd K r y q = 0) :
    dTot K (r - 1) y q = 0 := by
  rw [bd_apply, cO_eq_iff, cO_zero] at h; exact h

theorem stair_bot (hN : 1 ≤ N) (s : Int) (z : Tot K s)
    (hc : ∀ q : Fin (N + 1), 0 < q.1 → dTot K s z q = 0) :
    K.d_v _ 0 (dTot K s z ⟨0, by omega⟩) = 0 ∧ K.d_h _ 0 (dTot K s z ⟨0, by omega⟩) = 0 := by
  have h0 := congrFun (dTot_sq K s z) ⟨0, by omega⟩
  rw [dTot_zero, Pi.zero_apply, cO_eq_iff, cO_zero] at h0
  have h1 := congrFun (dTot_sq K s z) ⟨0 + 1, by omega⟩
  rw [dTot_succ, hc ⟨0 + 1, by omega⟩ (by simp)] at h1
  simp only [map_zero, cO_zero, smul_zero, zero_add, Pi.zero_apply] at h1
  rw [cO_eq_iff, cO_zero] at h1
  exact ⟨h1, h0⟩

theorem neg_one_sq' (k : Nat) : (-1 : Int) ^ k * (-1 : Int) ^ k = 1 := by
  rw [← mul_pow]; norm_num

theorem part1a (hV : VerticalConcentrated K) (hN : 1 ≤ N) (p : Int) (z₀ : K.obj p N)
    (hz : IsE2TopCocycle K hN p z₀) :
    ∃ w : K.obj (p + N + 1) 0, IsE2BotCocycle K (p + N + 1) w ∧ IsStaircase K p z₀ w := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, hu⟩ := hz
  let s0 : Tot K (p + ((n + 1 : Nat) : Int) + 1 - 1) :=
    sgl K _ (n + 1) (castObj K (p₂ := p + ((n + 1 : Nat) : Int) + 1 - 1 - ((n + 1 : Nat) : Int))
      (by omega) rfl z₀)
  let y : Tot K (p + ((n + 1 : Nat) : Int) + 1 - 1) := sgl K _ n
    (((-1 : Int) ^ (n + 1)) • castObj K (p₂ := p + ((n + 1 : Nat) : Int) + 1 - 1 - (n : Int))
      (q₂ := n) (by omega) (by omega) u)
  have hyN : y ⟨n + 1, by omega⟩ = 0 := sgl_ne K _ _ _ _ (by simp)
  have htop : bd K _ s0 ⟨n + 1, by omega⟩ = bd K _ y ⟨n + 1, by omega⟩ := by
    rw [bd_apply, bd_apply, dTot_sgl_at, dTot_sgl_next]
    simp only [dh_cO, dv_cO, map_zsmul, cO_zsmul, cO_cO]
    rw [← hu]
    simp only [cO_cO]
  obtain ⟨y', hy'N, b, hb, hbv, -⟩ := reduce K hV hN (p + ((n + 1 : Nat) : Int) + 1) (bd K (p + ((n + 1 : Nat) : Int) + 1) s0)
    (by intro q _; rw [dTot_bd]; rfl) y htop
  have hsb : bd K (p + ((n + 1 : Nat) : Int) + 1) (s0 - y') = sgl K _ 0 b := by
    rw [bd_sub, hb, add_sub_cancel_left]
  let z : Tot K (p + ((n + 1 : Nat) : Int)) := castTot K (by omega) (s0 - y')
  have hzc : ∀ q : Fin ((n + 1) + 1), 0 < q.1 → dTot K (p + ((n + 1 : Nat) : Int)) z q = 0 := by
    intro q hq
    rw [dTot_cT, cT_apply, dTot_of_bd K _ _ q (by rw [hsb, sgl_ne K _ 0 b q (by omega)]), cO_zero]
  have hb2 := stair_bot K hN (p + ((n + 1 : Nat) : Int)) z hzc
  refine ⟨castObj K (p₂ := p + ((n + 1 : Nat) : Int) + 1) (by simp only [Fin.val_mk]; omega) rfl (dTot K (p + ((n + 1 : Nat) : Int)) z ⟨0, by omega⟩), ⟨?_, ?_⟩,
    z, ?_, hzc, rfl⟩
  · rw [dv_cO, hb2.1, cO_zero]
  · rw [dh_cO, hb2.2, cO_zero]
  · show castObj K _ rfl (castTot K _ (s0 - y') ⟨(n + 1), _⟩) = z₀
    rw [cT_apply, Pi.sub_apply, hy'N, hyN, sub_zero]
    simp only [s0]
    rw [sgl_self, cO_cO, cO_cO]
    rfl

theorem part1c (p : Int) (a b : R) (z1 z2 : K.obj p N) (w1 w2 : K.obj (p + N + 1) 0)
    (h1 : IsStaircase K p z1 w1) (h2 : IsStaircase K p z2 w2) :
    IsStaircase K p (a • z1 + b • z2) (a • w1 + b • w2) := by
  obtain ⟨x1, e1, c1, o1⟩ := h1
  obtain ⟨x2, e2, c2, o2⟩ := h2
  have hd : dTot K (p + N) (a • x1 + b • x2) = a • dTot K (p + N) x1 + b • dTot K (p + N) x2 := by
    rw [dTot_add, dTot_smul, dTot_smul]
  refine ⟨a • x1 + b • x2, ?_, ?_, ?_⟩
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, cO_add, cO_smul, cO_smul, e1, e2]
  · intro q hq
    rw [hd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, c1 q hq, c2 q hq, smul_zero, smul_zero,
      add_zero]
  · rw [hd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, cO_add, cO_smul, cO_smul, o1, o2]


theorem top_cob_cast (hN : 1 ≤ N) {p p' : Int} (h : p = p') (z : K.obj p N)
    (hz : IsE2TopCoboundary K hN p z) : IsE2TopCoboundary K hN p' (castObj K h rfl z) := by
  subst h; exact hz

theorem topkill (hN : 1 ≤ N) (r : Int) (z : K.obj (r - N) N)
    (hz : IsE2TopCoboundary K hN (r - N) z) :
    ∃ y : Tot K (r - 1), bd K r y ⟨N, by omega⟩ = z := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, v, huv⟩ := hz
  refine ⟨sgl K (r - 1) (n + 1) (((-1 : Int) ^ (n + 1)) •
      castObj K (p₂ := r - 1 - ((n + 1 : Nat) : Int)) (by omega) rfl v) +
    sgl K (r - 1) n (castObj K (p₂ := r - 1 - (n : Int)) (q₂ := n) (by omega) (by omega) u), ?_⟩
  rw [bd_apply, dTot_add, Pi.add_apply, dTot_sgl_at, dTot_sgl_next, huv]
  simp only [dh_cO, dv_cO, map_zsmul, cO_zsmul, cO_cO, cO_add, smul_smul, neg_one_sq', one_smul]
  exact add_comm _ _

theorem bd_top_cob (hN : 1 ≤ N) (r : Int) (y : Tot K (r - 1)) :
    IsE2TopCoboundary K hN (r - N) (bd K r y ⟨N, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨castObj K (p₁ := r - 1 - (n : Int)) (q₁ := n) (p₂ := r - ((n + 1 : Nat) : Int)) (q₂ := n + 1 - 1) (by omega) (by omega)
      (y ⟨n, by omega⟩), ((-1 : Int) ^ (n + 1)) •
      castObj K (p₁ := r - 1 - ((n + 1 : Nat) : Int)) (p₂ := r - ((n + 1 : Nat) : Int) - 1) (by omega) rfl (y ⟨n + 1, by omega⟩), ?_⟩
  rw [bd_apply, dTot_succ]
  simp only [dh_cO, dv_cO, map_zsmul, cO_zsmul, cO_cO, cO_add]
  exact add_comm _ _

theorem part1b (hV : VerticalConcentrated K) (hN : 1 ≤ N) (p : Int) (z₀ z₀' : K.obj p N)
    (w w' : K.obj (p + N + 1) 0) (hs : IsStaircase K p z₀ w) (hs' : IsStaircase K p z₀' w')
    (hc : IsE2TopCoboundary K hN p (z₀ - z₀')) : IsE2BotCoboundary K (p + N + 1) (w - w') := by
  obtain ⟨x, ex, cx, ox⟩ := hs
  obtain ⟨x', ex', cx', ox'⟩ := hs'
  have hcyc : Cyc1 K (p + N) (x - x') := by
    intro q hq; rw [dTot_sub, Pi.sub_apply, cx q hq, cx' q hq, sub_zero]
  obtain ⟨y, hy⟩ := topkill K hN (p + N)
    (castObj K (p₂ := p + N - N) (by omega) rfl (z₀ - z₀')) (top_cob_cast K hN _ _ hc)
  obtain ⟨y', -, b, -, hbv, hb0⟩ := reduce K hV hN (p + N) (x - x') hcyc y (by
    rw [hy, Pi.sub_apply, cO_sub, ← ex, ← ex', cO_cO, cO_cO]; rfl)
  refine ⟨castObj K (p₂ := p + N + 1 - 1) (by omega) rfl b, ?_, ?_⟩
  · rw [dv_cO, hbv, cO_zero]
  · have : dTot K (p + N) (x - x') ⟨0, Nat.zero_lt_succ N⟩ =
        dTot K (p + N) x ⟨0, Nat.zero_lt_succ N⟩ - dTot K (p + N) x' ⟨0, Nat.zero_lt_succ N⟩ := by
      rw [dTot_sub]; rfl
    rw [← ox, ← ox', ← cO_sub, ← this, hb0, dh_cO, cO_cO, cO_cO]


theorem bd_zero (r : Int) : bd K r 0 = 0 := by
  unfold bd; rw [dTot_zero', cT_zero]

theorem part2a (hV : VerticalConcentrated K) (hN : 1 ≤ N) (p r : Int) (h : p + N = r)
    (z₀ : K.obj p N) (w : K.obj (p + N + 1) 0) (hs : IsStaircase K p z₀ w) :
    IsE2BotCoboundary K (p + N + 1) w ↔
      ∃ x : Tot K r, dTot K r x = 0 ∧
        x ⟨N, by omega⟩ = castObj K (p₂ := r - N) (by omega) rfl z₀ := by
  subst h
  obtain ⟨z, ez, cz, oz⟩ := hs
  rw [cO_eq_iff] at oz ez
  constructor
  · rintro ⟨b, hbv, hbw⟩
    refine ⟨z - sgl K (p + N) 0 (castObj K (p₂ := p + N - ((0 : Nat) : Int)) (by omega) rfl b),
      ?_, ?_⟩
    · funext ⟨q, hq⟩
      rw [dTot_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      rcases q with _ | _ | q
      · rw [dTot_sgl_at, pow_zero, one_smul, oz, hbw]
        simp only [dh_cO, cO_cO]
      · rw [cz ⟨0 + 1, hq⟩ (by simp), dTot_sgl_next]
        simp only [dv_cO, hbv, cO_zero]
      · rw [cz _ (by simp), dTot_sgl_far _ _ _ _ _ (by simp) (by simp)]
    · rw [Pi.sub_apply, sgl_ne K _ _ _ _ (by simp; omega), sub_zero]; exact ez
  · rintro ⟨x, hx, hxN⟩
    have hcyc : Cyc1 K (p + N) (z - x) := by
      intro q hq; rw [dTot_sub, hx, sub_zero]; exact cz q hq
    obtain ⟨y', -, b, -, hbv, hb0⟩ := reduce K hV hN (p + N) (z - x) hcyc 0 (by
      rw [bd_zero, Pi.sub_apply, ez, hxN]; exact sub_self _)
    refine ⟨castObj K (p₂ := p + N + 1 - 1) (by omega) rfl b, ?_, ?_⟩
    · rw [dv_cO, hbv, cO_zero]
    · rw [dTot_sub, hx, sub_zero] at hb0
      rw [eq_comm, cO_eq_iff] at oz
      rw [oz, hb0, dh_cO, cO_cO, cO_cO]

theorem part2b (hV : VerticalConcentrated K) (hN : 1 ≤ N) (r : Int) (x : Tot K r)
    (hx : dTot K r x = 0) :
    IsE2TopCoboundary K hN (r - N) (x ⟨N, by omega⟩) ↔
      ∃ (w : K.obj r 0) (y : Tot K (r - 1)), IsE2BotCocycle K r w ∧
        x - embedBot K r w = bd K r y := by
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := topkill K hN r _ hc
    obtain ⟨y', -, b, hb, hbv, hb0⟩ :=
      reduce K hV hN r x (by intro q _; rw [hx]; rfl) y hy.symm
    refine ⟨castObj K (p₂ := r) (by simp) rfl b, y', ⟨?_, ?_⟩, ?_⟩
    · rw [dv_cO, hbv, cO_zero]
    · rw [hx, Pi.zero_apply, eq_comm, cO_eq_iff, cO_zero] at hb0
      rw [dh_cO, hb0, cO_zero]
    · rw [embedBot_eq, cO_cO, cO_id, hb, add_sub_cancel_right]
  · rintro ⟨w, y, -, hxy⟩
    have : x ⟨N, by omega⟩ = bd K r y ⟨N, by omega⟩ := by
      rw [← hxy, Pi.sub_apply, embedBot_eq, sgl_ne K _ _ _ _ (by simp; omega), sub_zero]
    rw [this]; exact bd_top_cob K hN r y

theorem part2c (hN : 1 ≤ N) (p r : Int) (h : p + N + 1 = r) (w : K.obj r 0) :
    (∃ y : Tot K (r - 1), embedBot K r w = bd K r y) ↔
      ∃ (z₀ : K.obj p N) (w' : K.obj (p + N + 1) 0), IsStaircase K p z₀ w' ∧
        IsE2BotCoboundary K r (w - castObj K h rfl w') := by
  subst h
  constructor
  · rintro ⟨y, hy⟩
    let z : Tot K (p + N) := castTot K (by omega) y
    have hz : ∀ q : Fin (N + 1), dTot K (p + N) z q =
        castObj K (p₂ := p + N + 1 - q.1) (by omega) rfl (embedBot K _ w q) := by
      intro q
      rw [hy, bd_apply, cO_cO, dTot_cT, cT_apply]
    refine ⟨castObj K (p₂ := p) (by simp) rfl (z ⟨N, by omega⟩),
      castObj K (p₂ := p + N + 1) (by simp) rfl (dTot K (p + N) z ⟨0, by omega⟩),
      ⟨z, rfl, ?_, rfl⟩, ?_⟩
    · intro q hq; rw [hz, embedBot_eq, sgl_ne K _ _ _ _ (by omega), cO_zero]
    · refine ⟨0, map_zero _, ?_⟩
      rw [hz, embedBot_eq, sgl_self, cO_cO, cO_cO, cO_cO, map_zero, cO_zero, sub_eq_zero]
      rfl
  · rintro ⟨z₀, w', ⟨z, ez, cz, oz⟩, b, hbv, hbw⟩
    refine ⟨castTot K (by omega) z +
      sgl K _ 0 (castObj K (p₂ := p + N + 1 - 1 - ((0 : Nat) : Int)) (by omega) rfl b), ?_⟩
    funext ⟨q, hq⟩
    rw [bd_add, Pi.add_apply, bd_apply, bd_apply, dTot_cT, cT_apply, embedBot_eq]
    rcases q with _ | _ | q
    · rw [sgl_self, dTot_sgl_at, pow_zero, one_smul]
      rw [sub_eq_iff_eq_add'] at hbw
      rw [hbw, ← oz]
      simp only [cO_add, cO_cO, dh_cO]
    · rw [sgl_ne K _ _ _ _ (by simp), cz ⟨0 + 1, hq⟩ (by simp), dTot_sgl_next]
      simp only [dv_cO, hbv, cO_zero, add_zero]
    · rw [sgl_ne K _ _ _ _ (by simp), cz _ (by simp), dTot_sgl_far _ _ _ _ _ (by simp) (by simp)]
      simp only [cO_zero, add_zero]

end X223309H

namespace X223309H
open OMA.S_mo_223309

theorem p1_split (k : Type) [CommRing k] (d : Int) (f : ℤ →₀ k)
    (hd : ∀ m : Int, m < 0 → f m ≠ 0 → m ≤ d) : ∃ s : P1U0 k × P1U1 k d, checkDiff k d s = f := by
  refine ⟨(⟨-(f.filter (fun m => ¬ m < 0)), ?_⟩, ⟨f.filter (fun m => m < 0), ?_⟩), ?_⟩
  · intro m hm
    by_contra hneg
    apply hm
    simp [Finsupp.filter_apply, show m < 0 by omega]
  · intro m hm
    by_cases h : m < 0
    · exact hd m h (by simpa [Finsupp.filter_apply, h] using hm)
    · exfalso; apply hm; simp [Finsupp.filter_apply, h]
  · simp only [checkDiff, sub_neg_eq_add]
    exact Finsupp.filter_add_filter_not f _

theorem p1_a (k : Type) [CommRing k] (d : ℤ) (hd : d < 0) (s : P1U0 k × P1U1 k d)
    (h : checkDiff k d s = 0) : s = (⟨0, by simp⟩, ⟨0, by simp⟩) := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := s
  simp only [checkDiff] at h
  have hgf : g = f := sub_eq_zero.mp h
  subst hgf
  have : g = 0 := by
    ext m
    by_contra hm
    have h1 := hf m hm
    have h2 := hg m hm
    omega
  subst this
  rfl

theorem p1_b (k : Type) [CommRing k] (d : ℤ) (hd : -1 ≤ d) (f : ℤ →₀ k) :
    ∃ s : P1U0 k × P1U1 k d, checkDiff k d s = f :=
  p1_split k d f (fun m hm _ => by omega)

theorem p1_c (k : Type) [CommRing k] (s : P1U0 k × P1U1 k 0) :
    checkDiff k 0 s = 0 ↔ ∃ c : k, s.1.1 = Finsupp.single 0 c ∧ s.2.1 = Finsupp.single 0 c := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := s
  simp only [checkDiff]
  constructor
  · intro h
    have hgf : g = f := sub_eq_zero.mp h
    subst hgf
    refine ⟨g 0, ?_, ?_⟩ <;>
    · ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finsupp.single_apply, if_neg (fun h => hm h.symm)]
        by_contra h'
        have h1 := hf m h'
        have h2 := hg m h'
        omega
  · rintro ⟨c, h1, h2⟩
    rw [h1, h2, sub_self]

theorem p1_d (k : Type) [CommRing k] (f : ℤ →₀ k) :
    (∃ s : P1U0 k × P1U1 k (-2), checkDiff k (-2) s = f) ↔ f (-1) = 0 := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    simp only [checkDiff] at h
    subst h
    have h1 : a (-1) = 0 := by by_contra h'; have := ha _ h'; omega
    have h2 : b (-1) = 0 := by by_contra h'; have := hb _ h'; omega
    rw [Finsupp.sub_apply, h1, h2, sub_zero]
  · intro h
    refine p1_split k (-2) f (fun m hm hf => ?_)
    by_contra h'
    have : m = -1 := by omega
    subst this
    exact hf h

end X223309H

namespace X223309H
open OMA.S_mo_223309

def nn (p : Int) (q : Nat) : Nat :=
  if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 0) then 1 else 0

def TT (k : Type) [CommRing k] (a b : Nat) : (Fin a → k) →ₗ[k] (Fin b → k) where
  toFun f := fun _ => if h : 0 < a then f ⟨0, h⟩ else 0
  map_add' f g := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def dhK (k : Type) [CommRing k] (p : Int) (q : Nat) :
    (Fin (nn p q) → k) →ₗ[k] (Fin (nn (p + 1) q) → k) :=
  if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then TT k _ _ else 0

def dvK (k : Type) [CommRing k] (p : Int) (q : Nat) :
    (Fin (nn p q) → k) →ₗ[k] (Fin (nn p (q + 1)) → k) :=
  if p = 1 ∧ q = 0 then TT k _ _ else 0

def KK (k : Type) [CommRing k] : DoubleComplex k 1 where
  obj p q := Fin (nn p q) → k
  addCommGroup p q := inferInstance
  module p q := inferInstance
  d_h p q := dhK k p q
  d_v p q := dvK k p q
  d_h_sq p q x := by
    show dhK k (p + 1) q (dhK k p q x) = 0
    by_cases h : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
    · have h' : ¬ ((p + 1 = 0 ∧ q = 1) ∨ (p + 1 = 1 ∧ q = 0)) := by omega
      simp only [dhK, if_neg h', LinearMap.zero_apply]
    · simp only [dhK, if_neg h, LinearMap.zero_apply, map_zero]
  d_v_sq p q x := by
    show dvK k p (q + 1) (dvK k p q x) = 0
    have h' : ¬ (p = 1 ∧ q + 1 = 0) := by omega
    simp only [dvK, if_neg h', LinearMap.zero_apply]
  comm p q x := by
    show dvK k (p + 1) q (dhK k p q x) = dhK k p (q + 1) (dvK k p q x)
    have e1 : dvK k (p + 1) q (dhK k p q x) = 0 := by
      by_cases h : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)
      · have h' : ¬ (p + 1 = 1 ∧ q = 0) := by omega
        simp only [dvK, if_neg h', LinearMap.zero_apply]
      · simp only [dhK, if_neg h, LinearMap.zero_apply, map_zero]
    have e2 : dhK k p (q + 1) (dvK k p q x) = 0 := by
      by_cases h : p = 1 ∧ q = 0
      · have h' : ¬ ((p = 0 ∧ q + 1 = 1) ∨ (p = 1 ∧ q + 1 = 0)) := by omega
        simp only [dhK, if_neg h', LinearMap.zero_apply]
      · simp only [dvK, if_neg h, LinearMap.zero_apply, map_zero]
    rw [e1, e2]
  d_v_top p x := by
    show dvK k p 1 x = 0
    have h' : ¬ (p = 1 ∧ 1 = 0) := by omega
    simp only [dvK, if_neg h', LinearMap.zero_apply]

theorem KK_cO_apply (k : Type) [CommRing k] {p1 p2 : Int} {q1 q2 : Nat} (h1 : p1 = p2)
    (h2 : q1 = q2) (x : (KK k).obj p1 q1) (i : Fin (nn p2 q2)) :
    castObj (KK k) h1 h2 x i = x (Fin.cast (by subst h1 h2; rfl) i) := by
  subst h1 h2; rfl

theorem KK_dh_apply (k : Type) [CommRing k] (p : Int) (q : Nat) (x : (KK k).obj p q)
    (i : Fin (nn (p + 1) q)) :
    (KK k).d_h p q x i = if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then
      (if h : 0 < nn p q then x ⟨0, h⟩ else 0) else 0 := by
  show dhK k p q x i = _
  unfold dhK; split_ifs <;> first | rfl | exact dif_pos ‹_› | exact dif_neg ‹_›

theorem KK_dv_apply (k : Type) [CommRing k] (p : Int) (q : Nat) (x : (KK k).obj p q)
    (i : Fin (nn p (q + 1))) :
    (KK k).d_v p q x i = if p = 1 ∧ q = 0 then
      (if h : 0 < nn p q then x ⟨0, h⟩ else 0) else 0 := by
  show dvK k p q x i = _
  unfold dvK; split_ifs <;> first | rfl | exact dif_pos ‹_› | exact dif_neg ‹_›

end X223309H

namespace X223309H
open OMA.S_mo_223309

theorem nn_le (p : Int) (q : Nat) : nn p q ≤ 1 := by unfold nn; split_ifs <;> omega

theorem fin_nn_eq {p : Int} {q : Nat} (i : Fin (nn p q)) (h : 0 < nn p q) : i = ⟨0, h⟩ :=
  Fin.ext (by have := i.2; have := nn_le p q; simp; omega)

theorem nn_pos {p : Int} {q : Nat} (h : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
    (p = 2 ∧ q = 0)) : 0 < nn p q := by unfold nn; rw [if_pos h]; omega

theorem nn_zero {p : Int} {q : Nat} (h : ¬ ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
    (p = 2 ∧ q = 0))) : nn p q = 0 := by unfold nn; rw [if_neg h]

theorem KK_add_apply (k : Type) [CommRing k] {p : Int} {q : Nat} (x y : (KK k).obj p q)
    (i : Fin (nn p q)) : (x + y) i = x i + y i := rfl

theorem KK_neg_apply (k : Type) [CommRing k] {p : Int} {q : Nat} (x : (KK k).obj p q)
    (i : Fin (nn p q)) : (-x) i = -x i := rfl

theorem KK_zsmul_apply (k : Type) [CommRing k] {p : Int} {q : Nat} (n : Int) (x : (KK k).obj p q)
    (i : Fin (nn p q)) : (n • x) i = n • x i := rfl

theorem KK_zero_apply (k : Type) [CommRing k] {p : Int} {q : Nat} (i : Fin (nn p q)) :
    (0 : (KK k).obj p q) i = 0 := rfl

theorem KK_tot_zero (k : Type) [CommRing k] {r : Int} (q : Fin 2) (i : Fin (nn (r - q.1) q.1)) :
    (0 : Tot (KK k) r) q i = 0 := rfl

theorem wit_stair (k : Type) [CommRing k] (c : k) :
    IsStaircase (KK k) 0 (fun _ => c) (fun _ => -(-c)) := by
  let z : Tot (KK k) (0 + ((1 : Nat) : Int)) := fun _ _ => c
  refine ⟨z, ?_, ?_, ?_⟩
  · funext i; rw [KK_cO_apply]
  · rintro ⟨_ | _ | q, hq⟩ h0
    · simp at h0
    · rw [dTot_succ]
      funext i
      rw [KK_add_apply, KK_zsmul_apply, KK_cO_apply, KK_cO_apply, KK_dh_apply, KK_dv_apply]
      simp [z, nn, KK_zero_apply, KK_tot_zero]
    · omega
  · funext i
    rw [KK_cO_apply, dTot_zero, KK_cO_apply, KK_dh_apply]
    simp [z, nn]

theorem wit_bot (k : Type) [CommRing k] (c : k) :
    IsE2BotCoboundary (KK k) 2 (fun _ => -c) ↔ c = 0 := by
  constructor
  · rintro ⟨b, hbv, hbw⟩
    have h1 := congrFun hbv ⟨0, nn_pos (by norm_num)⟩
    rw [KK_dv_apply] at h1
    have h2 := congrFun hbw ⟨0, nn_pos (by norm_num)⟩
    rw [KK_cO_apply, KK_dh_apply] at h2
    simp [nn] at h1 h2
    rw [h1] at h2
    exact neg_eq_zero.mp h2
  · rintro rfl
    refine ⟨0, map_zero _, ?_⟩
    funext i
    rw [KK_cO_apply, map_zero]
    simp
    rfl

theorem wit_acyc (k : Type) [CommRing k] (r : Int) (x : Tot (KK k) r)
    (hx : dTot (KK k) r x = 0) :
    ∃ y : Tot (KK k) (r - 1),
      x = castTot (KK k) (by omega : (r - 1 : Int) + 1 = r) (dTot (KK k) (r - 1) y) := by
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨0, ?_⟩
    rw [dTot_zero', cT_zero]
    have hx0 := congrFun (congrFun hx ⟨0, by omega⟩) ⟨0, nn_pos (by norm_num)⟩
    rw [dTot_zero, KK_cO_apply, KK_dh_apply] at hx0
    simp [nn, KK_tot_zero] at hx0
    have hx1 := congrFun (congrFun hx ⟨0 + 1, by omega⟩) ⟨0, nn_pos (by norm_num)⟩
    rw [dTot_succ, KK_add_apply, KK_zsmul_apply, KK_cO_apply, KK_cO_apply, KK_dh_apply,
      KK_dv_apply, KK_tot_zero] at hx1
    simp [nn, hx0] at hx1
    have hx0' : x ⟨0, by omega⟩ ⟨0, nn_pos (by norm_num)⟩ = 0 := hx0
    have hx1' : x ⟨1, by omega⟩ ⟨0, nn_pos (by norm_num)⟩ = 0 := by
      have : -x ⟨1, by omega⟩ ⟨0, nn_pos (by norm_num)⟩ + 0 = 0 := hx1
      simpa using this
    funext ⟨q, hq⟩ i
    rcases q with _ | _ | q
    · rw [fin_nn_eq i (nn_pos (by norm_num))]; exact hx0'
    · rw [fin_nn_eq i (nn_pos (by norm_num))]; exact hx1'
    · omega
  by_cases hr2 : r = 2
  · subst hr2
    let a : k := x ⟨0, by omega⟩ ⟨0, nn_pos (by simp)⟩
    let b : k := x ⟨1, by omega⟩ ⟨0, nn_pos (by simp)⟩
    let y : Tot (KK k) (2 - 1) := fun q _ => if q.1 = 0 then a else a - b
    refine ⟨y, ?_⟩
    funext ⟨q, hq⟩ i
    rw [cT_apply, KK_cO_apply]
    rcases q with _ | _ | q
    · rw [fin_nn_eq i (nn_pos (by simp)), dTot_zero, KK_cO_apply, KK_dh_apply]
      simp [nn, a, y]
    · rw [fin_nn_eq i (nn_pos (by simp)), dTot_succ, KK_add_apply, KK_zsmul_apply, KK_cO_apply,
        KK_cO_apply, KK_dh_apply, KK_dv_apply]
      simp [nn, a, b, y]
    · omega
  · refine ⟨0, ?_⟩
    funext ⟨q, hq⟩ i
    exfalso
    have h0 : nn (r - ((⟨q, hq⟩ : Fin 2).1 : Int)) (⟨q, hq⟩ : Fin 2).1 = 0 :=
      nn_zero (by simp only [Fin.val_mk]; omega)
    exact (Fin.cast h0 i).elim0

end X223309H

theorem OMA.solution : type_of% @OMA.S_mo_223309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ N hN K hV
    exact ⟨fun p z₀ hz => X223309H.part1a K hV hN p z₀ hz,
      fun p z₀ z₀' w w' h1 h2 hc => X223309H.part1b K hV hN p z₀ z₀' w w' h1 h2 hc,
      fun p a b z1 z2 w1 w2 h1 h2 => X223309H.part1c K p a b z1 z2 w1 w2 h1 h2⟩
  · intro R _ N K r x
    exact X223309H.dTot_sq K r x
  · intro R _ N hN K hV r
    exact ⟨fun z₀ w hs => X223309H.part2a K hV hN (r - N) r (by omega) z₀ w hs,
      fun x hx => X223309H.part2b K hV hN r x hx,
      fun w _ => X223309H.part2c K hN (r - N - 1) r (by omega) w⟩
  · intro k _
    refine ⟨X223309H.p1_a k, X223309H.p1_b k, X223309H.p1_c k, X223309H.p1_d k, ?_⟩
    refine ⟨X223309H.KK k, fun c => fun _ => c, fun c => fun _ => -c, ?_, ?_, ?_, ?_⟩
    · intro p q h0 h1
      exact absurd h1 (by omega)
    · intro c
      exact X223309H.wit_stair k c
    · intro c
      exact X223309H.wit_bot k c
    · intro r x hx
      exact X223309H.wit_acyc k r x hx
