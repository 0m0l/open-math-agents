import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1

open Finset

private lemma rem_cases {L x : ℕ} (hx : x < 2*L) :
    x % L = if x < L then x else x-L := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma turn_if {L x y : ℕ} (hx : x < L) (hy : y < L) :
    (x+L-y)%L = if x < y then x+L-y else x-y := by
  rw [rem_cases (by omega)]
  split_ifs <;> omega

/-!
Two near-half turns force the third turn to have size two, in
one orientation or the other. The signs cannot vary as the third
vertex varies, since that would produce a deviation of two ticks
at the original vertex. Thus the remaining vertices form a module.
-/

private lemma turns {K p q r : ℕ} (hk : 9 ≤ K)
    (hp : p < 2*K) (hq : q < 2*K) (hr : r < 2*K)
    (h : let a := (q+2*K-p)%(2*K)
         let b := (r+2*K-q)%(2*K)
         let c := (p+2*K-r)%(2*K)
         (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
         (K ≤ a ∧ a+2 ≤ 2*K ∧ K ≤ b ∧ b+2 ≤ 2*K ∧ K ≤ c ∧ c+2 ≤ 2*K))
    (x : K ≤ (q+2*K-p)%(2*K)+1 ∧ (q+2*K-p)%(2*K) ≤ K+1)
    (y : K ≤ (r+2*K-q)%(2*K)+1 ∧ (r+2*K-q)%(2*K) ≤ K+1) :
    (q+2*K-p)%(2*K) ≠ K ∧
    ¬ (K ≤ (p+2*K-r)%(2*K)+1 ∧ (p+2*K-r)%(2*K) ≤ K+1) := by
  dsimp only at h
  simp only [turn_if hq hp, turn_if hr hq, turn_if hp hr] at h x y ⊢
  split_ifs at * <;> omega

private lemma rigid {K p q r s : ℕ} (hk : 9 ≤ K)
    (hp : p < 2*K) (hq : q < 2*K) (hr : r < 2*K) (hs : s < 2*K)
    (op : r+K = s ∨ s+K = r)
    (a : K ≤ (q+2*K-p)%(2*K)+1 ∧ (q+2*K-p)%(2*K) ≤ K+1)
    (b : K ≤ (q+2*K-r)%(2*K)+1 ∧ (q+2*K-r)%(2*K) ≤ K+1)
    (c : K ≤ (s+2*K-p)%(2*K)+1 ∧ (s+2*K-p)%(2*K) ≤ K+1)
    (e : (q+2*K-p)%(2*K) ≠ K) (f : (q+2*K-r)%(2*K) ≠ K) :
    p = r := by
  simp only [turn_if hq hp, turn_if hq hr, turn_if hs hp] at a b c e f
  split_ifs at * <;> omega

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1.H2 := by
  intro N K hk d P bd op tri prime T sub close
  have two (x y z : Fin N) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ P)
      (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :=
    turns hk (bd z hz x (sub hx)) (bd x (sub hx) y (sub hy))
      (bd y (sub hy) z hz) (tri z hz x (sub hx) y (sub hy) zx xy zy)
      (close x hx z hz y (sub hy) zx.symm xy zy)
      (close y hy x (sub hx) z hz xy.symm zy.symm zx.symm)
  constructor
  · by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
    exact (two x y z hx hy (sub hz) xy xz.symm yz.symm).2
      (close z hz y (sub hy) x (sub hx) yz.symm xz.symm xy.symm)
  intro big
  by_contra! h
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp h
  have same (a b : Fin N) (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b)
      (z w : Fin N) (hz : z ∈ P) (hw : w ∈ P) (za : z ≠ a) (zb : z ≠ b)
      (wa : w ≠ a) (wb : w ≠ b) : d z a = d w a := by
    by_cases zw : z = w
    · rw [zw]
    exact rigid hk (bd z hz a (sub ha)) (bd a (sub ha) b (sub hb))
      (bd w hw a (sub ha)) (bd a (sub ha) w hw) (op a (sub ha) w hw wa.symm)
      (close a ha z hz b (sub hb) za.symm ab zb)
      (close a ha w hw b (sub hb) wa.symm ab wb)
      (close a ha z hz w hw za.symm wa.symm zw)
      (two a b z ha hb hz ab za zb).1 (two a b w ha hb hw ab wa wb).1
  let U := (P.erase x).erase y
  have cu : U.card = P.card - 1 - 1 := by
    dsimp [U]
    rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,sub hy⟩), card_erase_of_mem (sub hx)]
  have us : U ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨a,ha,na,z,hz,w,hw,diff⟩ := prime U us (by omega) (by omega)
  obtain ⟨zy,zp⟩ := mem_erase.mp hz
  obtain ⟨wy,wp⟩ := mem_erase.mp hw
  have zx := (mem_erase.mp zp).1
  have wx := (mem_erase.mp wp).1
  by_cases e : a = x
  · subst a
    exact diff (same x y hx hy xy z w (us hz) (us hw) zx zy wx wy)
  have f : a = y := by
    by_contra ne
    exact na (mem_erase.mpr ⟨ne, mem_erase.mpr ⟨e,ha⟩⟩)
  subst a
  exact diff (same y x hy hx xy.symm z w (us hz) (us hw) zy zx wy wx)
