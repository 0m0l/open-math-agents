import OMAReductions.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → d - m = 15 → 2 ≤ m →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

def H2 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → d - m = 16 → 2 ≤ m →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

def H3 : Prop :=
 ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m+3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
 r1+e ≤ (d - 1)*(d - m) →
 let srH : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if a1 ≤ d - k then min (a0 : ℝ) ae else
  let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2)*↑(d - k))
  let A := 5*(a0 : ℝ) / (5+ys); let β := 16*ys / (16*ys+1)
  let R := if A+ae = 0 then 0 else A*ae*(A ^ 2+3*A*ae+(ae : ℝ) ^ 2) / (A+ae) ^ 3
  (1 - β)*min A ae+β*R
 let th : ℕ → ℕ → ℕ → ℕ → ℝ := fun k a1 a0 ae =>
  if k ≤ d - 2 then (((a1 : ℝ)+srH k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
 let xV : ℕ → ℝ → ℝ := fun k θ => (k : ℝ)+θ*((d : ℝ) - 1 - k)
 let y : ℝ := ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2)*↑(d - m))
 5*r0 ≤ (5+y)*e → 1 / 1024 < xV m (th m r1 r0 e) / ↑(d - 1) → d - m = 17 → 2 ≤ m →
 ∃ α : ℝ, 0 ≤ α ∧
 (∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
 (∀ r, a r+du r+w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r+du r+(e - w r) ≤ (d - 1)*(d - m - 1)) →
 -α ≤ ∑ r, (a r : ℝ)*(th m r1 r0 e - th (m+1) (r1 - a r+du r) (r0+w r) (e - w r))) ∧
 (∀ c, c ≤ d - m ∧ c ≤ d - 1 ∧ c ≤ e →
 let θ0 := th m r1 r0 e; let θW := th m (r1+c) (r0+d - 2 - c) (e - c)
 let H0 := srH m r1 r0 e; let μ0 := ↑(d - m)*xV m θ0; let μW := ↑(d - m)*xV m θW
 let x1 := xV (m+1) θ0; let C1 := (↑(d - (m+1)) : ℝ)*↑(d - 1 - (m+1))
 let B1 := ∑ j ∈ Finset.Ico (m+1) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 let P1 := ∏ j ∈ Finset.Ico (m+1) (d - 1), xV j (max θ0 θW)*(xV j θ0 - 1) / (xV j θ0*(xV j (max θ0 θW) - 1))
 let Q0 := H0*↑(d - m) - (r0 - H0)*max 0 (μW - μ0) / (xV m θ0 - 1) - r0*max μ0 μW*(1 - P1)
 let Mlin := max 0 (max μ0 μW - ↑(d - (m+1))*x1 - 1)*B1+C1 / x1
 let Mc := ↑(d - (m+1))*xV (m+2) θ0*∑ j ∈ Finset.Ico (m+2) (d - 1), ↑(d - 1 - j) / (xV j θ0*(xV j θ0 - 1))
 α*(Mlin+(1 - 1 / x1)*Mc) ≤ Q0 ∧ α*(Mlin+Mc) ≤ H0+Q0)

open scoped BigOperators

theorem main : H1 → H2 → H3 → OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e srH th xV y h5 hX hb15 hb17 hm2
  have hcases : d - m = 15 ∨ d - m = 16 ∨ d - m = 17 := by omega
  rcases hcases with h | h | h
  · exact h1 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX h hm2
  · exact h2 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX h hm2
  · exact h3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e h5 hX h hm2

end OMA.R_mo_264127_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
