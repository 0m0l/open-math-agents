import OMAStatements.S_mo_252377
import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas

open OMA.S_mo_252377
namespace Pontryagin

abbrev V := Fin 2 → ℚ
def Z (x : ℚ) := ∃ n : ℤ, x = n

lemma globalEq (d : ℕ) (C : Set (Fin d → ℚ)) :
    dualLattice C = dualLatticeInv2 C ∩ dualLatticeLoc2 C := by
  ext f
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨z, hz⟩ := h v hv
      exact ⟨z, 0, by simpa using hz⟩
    · intro v hv
      obtain ⟨z, hz⟩ := h v hv
      exact ⟨z, 1, odd_one, by simpa using hz⟩
  · rintro ⟨h, g⟩ v hv
    obtain ⟨a, k, ha⟩ := h v hv
    obtain ⟨b, m, ⟨t, rfl⟩, hb⟩ := g v hv
    have hc : IsCoprime (2 : ℤ) (2*t+1) := ⟨-t, 1, by ring⟩
    have hd : IsCoprime ((2 : ℤ)^k) (2*t+1) := hc.pow_left
    obtain ⟨u, w, hw⟩ := hd
    have he : (u : ℚ)*2^k + w*(2*(t : ℚ)+1) = 1 := by exact_mod_cast hw
    push_cast at hb
    have hn : (2*(t : ℚ)+1) ≠ 0 := by
      exact_mod_cast (show 2*t+1 ≠ 0 by omega)
    replace ha := (eq_div_iff (by positivity)).mp ha
    replace hb := (eq_div_iff hn).mp hb
    refine ⟨u*a+w*b, ?_⟩
    push_cast
    rw [← ha, ← hb]
    linear_combination -(∑ i, f i * v i) * he

lemma four :
    smoothLattice4 = plLattice4 ∧
    dualLattice plLattice4 = {f | ∃ z : ℤ, f 0 = (z : ℚ) / 3} := by
  have e : smoothLattice4 = plLattice4 := by
    ext v
    simp only [smoothLattice4, plLattice4, Set.mem_ofPred_eq, hirzebruchL1]
    exact exists_congr fun n => by rw [div_eq_iff (by norm_num), mul_comm]
  refine ⟨e, ?_⟩
  rw [← e]
  ext f
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h (fun _ => 3) ⟨1, by norm_num⟩
    exact ⟨z, (eq_div_iff (by norm_num)).mpr (by simpa using hz)⟩
  · rintro ⟨z, hz⟩ v ⟨n, hn⟩
    exact ⟨z*n, by simp [hz, hn]; ring⟩

lemma smooth (v : V) :
    v ∈ smoothLattice8 ↔ Z (v 0) ∧ Z (v 1) ∧ Z (hirzebruchL2 (v 0) (v 1)) := by
  rw [smoothLattice8, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨⟨18*a+25*b, ?_⟩, ⟨9*a+10*b, ?_⟩, ⟨a+b, ?_⟩⟩ <;>
      simp [cp2SqVec, cp4Vec, hirzebruchL2, zsmul_eq_mul] <;> ring
  · rintro ⟨_, ⟨b,hb⟩, ⟨s,hs⟩⟩
    unfold hirzebruchL2 at hs
    refine ⟨10*s-b, b-9*s, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, zsmul_eq_mul] <;> linarith

lemma pl (v : V) :
    v ∈ plLattice8 ↔ Z (v 0) ∧ Z (hirzebruchL2 (v 0) (v 1)) := by
  rw [plLattice8, SetLike.mem_coe, Submodule.mem_span_triple]
  constructor
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨⟨18*a+25*b, ?_⟩, ⟨a+b+8*c, ?_⟩⟩ <;>
      simp [cp2SqVec, cp4Vec, milnorPL8Vec, hirzebruchL2, zsmul_eq_mul] <;> ring
  · rintro ⟨⟨x,hx⟩, ⟨s,hs⟩⟩
    unfold hirzebruchL2 at hs
    let c := 5*(x+45*s)
    let b := -257*(x+45*s)
    refine ⟨10*(s-8*c)-b, b-9*(s-8*c), c, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, milnorPL8Vec, zsmul_eq_mul, b, c] <;> linarith

lemma ds (f : V) :
    f ∈ dualLattice smoothLattice8 ↔ Z (7*f 0 + f 1) ∧ Z (-45*f 0) := by
  constructor
  · intro h
    have a := h ![7,1] ((smooth _).2 ⟨⟨7,by norm_num⟩,⟨1,by norm_num⟩,
      ⟨0,by norm_num [hirzebruchL2]⟩⟩)
    have b := h ![-45,0] ((smooth _).2 ⟨⟨-45,by norm_num⟩,⟨0,by norm_num⟩,
      ⟨1,by norm_num [hirzebruchL2]⟩⟩)
    simpa [Z, Fin.sum_univ_two, mul_comm] using And.intro a b
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩ v hv
    obtain ⟨_,⟨b,hb⟩,⟨s,hs⟩⟩ := (smooth v).1 hv
    refine ⟨m*b+n*s, ?_⟩
    rw [Fin.sum_univ_two]
    push_cast
    rw [← hm, ← hn, ← hb, ← hs]
    unfold hirzebruchL2
    ring

lemma dp (f : V) :
    f ∈ dualLattice plLattice8 ↔ Z (f 0 + f 1 / 7) ∧ Z (45*f 1 / 7) := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h ![1,1/7] ((pl _).2 ⟨⟨1,by norm_num⟩,
      ⟨0,by norm_num [hirzebruchL2]⟩⟩)
    obtain ⟨n,hn⟩ := h ![0,45/7] ((pl _).2 ⟨⟨0,by norm_num⟩,
      ⟨1,by norm_num [hirzebruchL2]⟩⟩)
    simp [Fin.sum_univ_two] at hm hn
    exact ⟨⟨m,by linarith⟩,⟨n,by linarith⟩⟩
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩ v hv
    obtain ⟨⟨x,hx⟩,⟨s,hs⟩⟩ := (pl v).1 hv
    refine ⟨m*x+n*s, ?_⟩
    rw [Fin.sum_univ_two]
    push_cast
    rw [← hm, ← hn, ← hx, ← hs]
    unfold hirzebruchL2
    ring

lemma smoothDual :
    dualLattice smoothLattice8 =
      (Submodule.span ℤ ({p1SqDual, p2Dual, l2Dual} : Set V) : Set V) := by
  ext f
  rw [ds, SetLike.mem_coe, Submodule.mem_span_triple]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    refine ⟨0,m,n,?_⟩
    funext i
    fin_cases i <;> simp [p2Dual, l2Dual, zsmul_eq_mul] <;> linarith
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨⟨7*a+b,?_⟩,⟨-45*a+c,?_⟩⟩ <;>
      simp [p1SqDual, p2Dual, l2Dual, zsmul_eq_mul] <;> ring

lemma plDual :
    dualLattice plLattice8 =
      (Submodule.span ℤ ({p1SqDual, l2Dual} : Set V) : Set V) := by
  ext f
  rw [dp, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    refine ⟨m,n,?_⟩
    funext i
    fin_cases i <;> simp [p1SqDual, l2Dual, zsmul_eq_mul] <;> linarith
  · rintro ⟨a,b,rfl⟩
    refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩ <;>
      simp [p1SqDual, l2Dual, zsmul_eq_mul] <;> ring

lemma idx (k : ℕ) : (k : ℚ) • p2Dual ∈ dualLattice plLattice8 ↔ 7 ∣ k := by
  rw [dp]
  simp [p2Dual, Z]
  constructor
  · rintro ⟨⟨m,hm⟩,_⟩
    have he : (k : ℤ) = m*7 := by exact_mod_cast (div_eq_iff (by norm_num)).mp hm
    omega
  · rintro ⟨m,rfl⟩
    refine ⟨⟨m,?_⟩,⟨45*(m : ℤ),?_⟩⟩ <;> push_cast <;> ring

lemma residue (f : V) (hf : f ∈ dualLattice smoothLattice8) :
    ∃! r : Fin 7, (f - (r.val : ℚ) • p2Dual) ∈ dualLattice plLattice8 := by
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (ds f).1 hf
  let r : Fin 7 := ⟨(m%7).toNat, by omega⟩
  have hr : m = 7*(m/7) + (r.val : ℤ) := by dsimp [r]; omega
  have hq : (m : ℚ) = 7*((m/7 : ℤ) : ℚ) + r.val := by exact_mod_cast hr
  refine ⟨r, (dp _).2 ?_, ?_⟩
  · refine ⟨⟨m/7,?_⟩,⟨45*(m/7)+n,?_⟩⟩ <;> simp [p2Dual] <;> linarith
  · intro y hy
    obtain ⟨⟨a,ha⟩,_⟩ := (dp _).1 hy
    simp [p2Dual] at ha
    have he : (m : ℚ) = 7*a + y.val := by linarith
    have hi : m = 7*a + (y.val : ℤ) := by exact_mod_cast he
    apply Fin.ext
    omega

lemma loc :
    dualLatticeLoc2 plLattice8 = dualLatticeLoc2 smoothLattice8 := by
  ext f
  constructor
  · intro h v hv
    obtain ⟨a,_,s⟩ := (smooth v).1 hv
    exact h v ((pl v).2 ⟨a,s⟩)
  · intro h v hv
    obtain ⟨⟨x,hx⟩,⟨s,hs⟩⟩ := (pl v).1 hv
    unfold hirzebruchL2 at hs
    have hv' : (7 : ℚ) • v ∈ smoothLattice8 := by
      apply (smooth _).2
      refine ⟨⟨7*x,?_⟩,⟨x+45*s,?_⟩,⟨7*s,?_⟩⟩ <;>
        simp [hirzebruchL2] <;> linarith
    obtain ⟨z,m,hm,he⟩ := h _ hv'
    refine ⟨z,m*7,hm.mul (by decide),?_⟩
    rw [Int.cast_mul, Int.cast_ofNat, div_mul_eq_div_div, eq_div_iff (by norm_num), ← he]
    simp [Fin.sum_univ_two]
    ring

end Pontryagin

open Pontryagin

theorem OMA.solution : type_of% @OMA.S_mo_252377.main := by
  have good : p2Dual ∈ dualLattice smoothLattice8 := by
    rw [ds]
    exact ⟨⟨1,by norm_num [p2Dual]⟩,⟨0,by norm_num [p2Dual]⟩⟩
  have bad : p2Dual ∉ dualLattice plLattice8 := by
    simpa using (idx 1).not.mpr (by decide)
  refine ⟨globalEq, fun _ _ _ h _ g v hv => g v (h hv), ?_, ?_, ?_, ?_,
    four, smooth, pl, smoothDual, plDual, ⟨good,bad⟩, idx, residue, loc, ?_, ?_⟩
  · intros
    unfold hirzebruchL1
    ring
  · intros
    unfold hirzebruchL2 hirzebruchL1
    ring
  · intros
    unfold hirzebruchL3 hirzebruchL2 hirzebruchL1
    ring
  · norm_num [hirzebruchL1, hirzebruchL2, hirzebruchL3]
  · rw [globalEq] at good
    exact good.1
  · intro h
    apply bad
    rw [globalEq] at good ⊢
    exact ⟨h, loc.symm ▸ good.2⟩
