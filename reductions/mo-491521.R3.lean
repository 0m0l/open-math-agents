import OMAStatements.S_mo_491521
import Mathlib
/-!
# Hamming balls and deletion residuals on centers with bounded run lengths

Source: https://mathoverflow.net/questions/491521
Proof: @Rainbows4Blood

Delete an equal pair, moving it to the front by a cutoff-preserving rotation.
Conditional on smaller dimensions, each extra equal bit peels one unit from
the error radius until the constant-center reference residual is empty.
For k at least two this leaves only tails with no run of r+3-floor(k/2)
equal bits. The two remaining counting inequalities concern disjoint error
densities and use the exact first-bit condition on the outer Hamming layer.
The explicit binomial polynomial removes the constant-centered count from
both hypotheses. Two further variation strata are settled by encoding the
isolated errors as a matching on the changing bonds of the center.
The remaining hypotheses also exclude every variation level settled by the
explicit cyclic run count. Contract the flat bonds on which the error mask
stays constant and encode the resulting cyclic word by its one-runs. A
selected flat bond on which the error changes gives a cut into positive runs.
A second test bounds each error-change stratum by its size and the number
of admissible change sets. Each such set contains at most one light word.
-/

namespace OMA.R_mo_491521_R3
open Finset OMA.S_mo_491521
/-- Bound the low-jump inner count by a positive binomial sum and one boundary layer. -/
def H1 : Prop := ∀ (m k r : ℕ), 2 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 →
  m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → 3*r ≤ m+3 →
  ∀ (b : Fin 2) (z : Fin (m+3) → Fin 2), jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  volume (m+3) (k-1) r z ≤ allowance (m+3) k r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=k ∧ x 0≠b)).card

/-- Bound the ordinary ball size by the binomial deficit and the signed cut count. -/
def H2 : Prop := ∀ (m k r s : ℕ),2 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 → m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → m+3 < 3*r → m+3=2*r+s+2 → 2 ≤ s →
  ∀ z : Fin (m+3) → Fin 2, jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let alt : ℕ → Fin 2 := Nat.rec 1 (fun _ a => 1-a)
  let w (i : ℕ) : ℤ := @ite ℤ (bit i=alt i) ((inferInstance : DecidableEq (Fin 2)) (bit i) (alt i)) 1 (-1)
  let P (i : ℕ) := ∑ a ∈ range i,w a
  let score (S : Finset (Fin (m+2))) := (-1:ℤ)^S.card*P (m+3)+∑ i : Fin (m+2),
    (if i∈S then 2*(-1:ℤ)^(S.filter (fun t => t.val < i.val)).card else 0)*P (i.val+1)
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  (∑ e ∈ range (r+1),(m+3).choose e) ≤ allowance (m+3) k r+
  (univ.filter (fun S : Finset (Fin (m+2)) =>
    (S.card < m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score S)) ∨
    (S.card=m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score S)))).card

/-- Deletion induction lifts the two residual bounds for any certified collection of change levels. -/
def H3 : Prop := 
  let C:=Nat.choose
  let deficit (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let digit {N : ℕ} (z : Fin N → Fin 2) (i : ℕ) : Fin 2 := if p : i<N then z ⟨i,p⟩ else 0
  let short (N L : ℕ) (z : Fin N → Fin 2) := ¬ ∃ a : ℕ, a+L ≤ N ∧ ∀ j<L, digit z (a+j)=digit z a
  ∀ (covered : ℕ → ℕ → ℕ → ℕ → Prop),
  (∀ (m j r : ℕ) (b : Fin 2) (z : Fin (m+3) → Fin 2), 2*r+4 ≤ m+3 →
  covered (m+3) (j+1) r (jumps z) → volume (m+3) j r z ≤ deficit (m+3) (j+1) r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=j+1 ∧ x 0≠b)).card) →
  (∀ (m k r : ℕ), 2 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 →
  m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → 3*r ≤ m+3 →
  ∀ (b : Fin 2) (z : Fin (m+3) → Fin 2), jumps z+2 < k+2*r →
  short (m+3) (r+1-k/2+2) z →
  (¬ covered (m+3) k r (jumps z)) →
  volume (m+3) (k-1) r z ≤ deficit (m+3) k r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=k ∧ x 0≠b)).card) → (∀ (m k r s : ℕ),2 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 → m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → m+3 < 3*r → m+3=2*r+s+2 → 2 ≤ s →
  ∀ z : Fin (m+3) → Fin 2, jumps z+2 < k+2*r →
  short (m+3) (r+1-k/2+2) z →
  let alt : ℕ → Fin 2 := Nat.rec 1 (fun _ a => 1-a)
  let w (i : ℕ) : ℤ := @ite ℤ (digit z i=alt i) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)
  let P (i : ℕ) := ∑ a ∈ range i,w a
  let score (S : Finset (Fin (m+2))) := (-1:ℤ)^S.card*P (m+3)+∑ i : Fin (m+2),
    (if i∈S then 2*(-1:ℤ)^(S.filter (fun t => t.val < i.val)).card else 0)*P (i.val+1)
  (¬ covered (m+3) k r (jumps z)) →
  (∑ e ∈ range (r+1),C (m+3) e) ≤ deficit (m+3) k r+
  (univ.filter (fun S : Finset (Fin (m+2)) =>
    (S.card < m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score S)) ∨
    (S.card=m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score S)))).card) →
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), 2*d<n → volume n k d y ≤ volume n k d (fun _=>1)

/-- The marked run count and the change-set capacity each certify the signed residual inequality. -/
def H4 : Prop :=
  let C:=Nat.choose
  let deficit (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ deficit N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ deficit N k r
  (∀ (m j r : ℕ) (b : Fin 2) (z : Fin (m+3) → Fin 2), 2*r+4 ≤ m+3 →
  covered (m+3) (j+1) r (jumps z) → volume (m+3) j r z ≤ deficit (m+3) (j+1) r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=j+1 ∧ x 0≠b)).card)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_491521.main := by
  intro sparse dense lift_bound valid n k d y _ dim
  let C:=Nat.choose
  let deficit (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ deficit N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ deficit N k r
  exact lift_bound covered valid sparse dense n k d y dim
end OMA.R_mo_491521_R3
