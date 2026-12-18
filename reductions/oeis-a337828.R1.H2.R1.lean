import OMAReductions.R_oeis_a337828_R1

/-! A repeated prime lets us remove its square from the index in the
local half-exponent congruence. Certify the small-prime exclusions
and discard the smallest possible remaining cofactor as well. -/
namespace OMA.R_oeis_a337828_R1_H2_R1
open OMA.S_oeis_a337828

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem smallTable : ∀ i : Fin 128,
    let p := 4*(i.val+1)+1
    ¬ 3^(p-1) ≡ 1 [MOD p^2] := by decide +kernel

private theorem largePrime {p : ℕ} (hp : p.Prime) (h4 : p%4=1)
    (h : 3^(p-1) ≡ 1 [MOD p^2]) : 513<p := by
  by_contra! small
  have pos := hp.two_le
  let i : Fin 128 := ⟨p/4-1, by omega⟩
  have eq : 4*(i.val+1)+1=p := by dsimp [i]; omega
  have hh := smallTable i
  dsimp only at hh
  rw [eq] at hh
  exact hh h

private theorem squareShape {p : ℕ} (hp : 0<p) (ho : p%2=1) :
    p^2 = 1 + 2*((p-1)*((p+1)/2)) := by
  have h₁ : p-1+1=p := by omega
  have h₂ : 2*((p+1)/2)=p+1 := by omega
  calc
    p^2 = 1+(p-1)*(p+1) := by nlinarith only [h₁]
    _ = 1+(p-1)*(2*((p+1)/2)) := congrArg (fun z => 1+(p-1)*z) h₂.symm
    _ = _ := by ring

private theorem localCofactor {p r : ℕ} (hp : 0<p) (odd : p%2=1)
    (hr : 0<r) (fermat : 3^(p-1) ≡ 1 [MOD p^2])
    (global : p^2 ∣ 3^((p^2*r-1)/2)+1) :
    p^2 ∣ 3^((r-1)/2)+1 := by
  have expand : p^2*r = r+2*((p-1)*(((p+1)/2)*r)) := by
    rw [squareShape hp odd]
    ring
  have exp : (p^2*r-1)/2=(r-1)/2+(p-1)*(((p+1)/2)*r) := by
    rw [expand]
    omega
  have h : 3^((p^2*r-1)/2) ≡ 3^((r-1)/2) [MOD p^2] := by
    rw [exp,pow_add,pow_mul]
    simpa using (fermat.pow (((p+1)/2)*r)).mul_left (3^((r-1)/2))
  exact Nat.modEq_zero_iff_dvd.mp
    ((h.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr global))

def H1 : Prop := ∀ p r : ℕ, 513<p → p.Prime → p%8=1 → 13≤r → r%8=5 →
  (p^2*r)%240=101 → 3^(p-1) ≡ 1 [MOD p^2] → HalfCondition (p^2*r) →
  ¬p^2 ∣ 3^((r-1)/2)+1

def H2 : Prop := ∀ p r : ℕ, 513<p → p.Prime → p%8=5 → 13≤r → r%8=5 →
  (p^2*r)%240=101 → 3^(p-1) ≡ 1 [MOD p^2] → HalfCondition (p^2*r) →
  ¬p^2 ∣ 3^((r-1)/2)+1

theorem main : H1 → H2 → OMA.R_oeis_a337828_R1.H2 := by
  intro first second k p progression hp h4 hpk hw half hglobal
  have big := largePrime hp h4 hw
  have hodd : p%2=1 := by omega
  obtain ⟨r,rfl⟩ := hpk
  have hr : 0<r := by
    by_contra! bad
    have : r=0 := by omega
    simp [this] at progression
  have localDiv := localCofactor hp.pos hodd hr hw
    ((Nat.dvd_mul_right (p^2) r).trans hglobal)
  have kp : (p^2*r)%8=5 := by omega
  have pr : p%8=1 ∨ p%8=5 := by omega
  have rp : r%8=5 := by
    rw [Nat.mul_mod, Nat.pow_mod] at kp
    rcases pr with h|h <;> simpa [h] using kp
  have large : 13≤r := by
    by_contra! small
    have : r=5 := by omega
    subst r
    have bound := Nat.le_of_dvd (by decide : 0<3^((5-1)/2)+1) localDiv
    norm_num at bound
    have powBound : p≤p^2 := Nat.le_self_pow (by decide) p
    omega
  rcases pr with h|h
  · exact first p r big hp h large rp progression hw half localDiv
  · exact second p r big hp h large rp progression hw half localDiv

end OMA.R_oeis_a337828_R1_H2_R1
