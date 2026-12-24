import OMAStatements.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra
import Mathlib

/-
Adaptation of Sulaiman Appozai's construction and Tyler Wildberger's Mathlib proof.
Source https://github.com/TWildberger/graham-pebbling-conjecture/tree/952f7f06e4f2cf7b19f1e1f8e8947ba80430d05e
Changes here combine the eight GrahamPebbling modules, port them to Lean 4.33.1,
and identify the two equivalent move relations to apply the result to this target.

NOTICE — Graham's Pebbling Conjecture Disproof (Mathlib / FormalConjectures Bridge)

This repository is licensed under the Apache License, Version 2.0 (see LICENSE).

Attribution of Third-Party Apache-2.0 Components:

1. Bipartite-Square Counterexample & Core Lean 4.34.1 Formalization (`GrahamPebbling/Balance.lean`,
   `GrahamPebbling/Model.lean`, `GrahamPebbling/PlayBalance.lean`, `GrahamPebbling/WordGraph.lean`,
   `GrahamPebbling/ProductLoss.lean`, `GrahamPebbling/FactorPrice.lean`, `GrahamPebbling/Main.lean`):
   - Original author: Sulaiman Appozai (2026), "Counterexamples to Graham's pebbling conjecture",
     Hexagon 2612.03582v1 (https://hexagonmath.org/2612.03582v1), Zenodo archive v1.0.0
     (https://doi.org/10.5281/zenodo.25340584), and https://github.com/Appozai/Graph-Pebbling
     (released under Apache-2.0 for code / Lean sources).
   - Modifications in this repository by Tyler Wildberger (2026): ported to Lean 4.36.0 `module`
     system (`module`, `public import`, `@[expose] public section`) and silenced top-level `#print`
     commands for clean `-DwarningAsError=true` library builds.

2. `PebblingNumberConjecture` Challenge Definitions (`Challenge.lean`, `Solution.lean`):
   - Adapted from `FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`,
     Copyright 2025 The Formal Conjectures Authors (https://github.com/google-deepmind/formal-conjectures),
     licensed under Apache-2.0.

3. Mathlib `SimpleGraph` & `sInf` Semantic Bridge, Non-Vacuity Proof, and Multi-Kernel Audit
   (`GrahamPebbling/Bridge.lean`, `Solution.lean`, `Audit.lean`):
   - Copyright 2026 Tyler Wildberger, licensed under Apache-2.0.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

-- Balance
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


/- Core Lean only. A conditional integer balance certificate.
   Flow is the original integral arc count. The column sum seen by the
   inequality omits arcs from dormant centers. No execution of the
   resulting vector as a legal history is assumed. -/
namespace BipartiteBalance

variable {V : Type}

def total (l : List V) (f : V → Nat) : Nat :=
  (l.map f).sum

@[simp] theorem total_nil (f : V → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (v : V) (l : List V) (f : V → Nat) :
    total (v :: l) f = f v + total l f := by simp [total]

theorem total_add (l : List V) (f g : V → Nat) :
    total l (fun v => f v + g v) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total_cons, ih]; omega

theorem total_mul (l : List V) (c : Nat) (f : V → Nat) :
    total l (fun v => c * f v) = c * total l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih, Nat.mul_add]

theorem total_mono (l : List V) (f g : V → Nat)
    (h : ∀ i, f i ≤ g i) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih => exact Nat.add_le_add (h v) ih

theorem exchange (l r : List V) (f : V → V → Nat) :
    total l (fun i => total r (f i)) =
    total r (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil =>
    simp only [total_nil]
    induction r with
    | nil => rfl
    | cons a r ih => simp only [total_cons]; omega
  | cons a l ih =>
    simp only [total_cons]
    rw [ih, total_add]

inductive Kind where
  | plain
  | active
  | dormant
  | receiver
  deriving DecidableEq

-- a is all arrivals, b is arrivals remaining after ignoring dormant sources.
-- g is required final stock. k distinguishes original, undeleted sites.
def Local (k : Kind) (x g a b : Nat) : Prop :=
  match k with
  | .plain => a = b
  | .active => x = 3 ∧ g = 0 ∧ 0 < a ∧ a = b
  | .dormant => x = 3 ∧ g = 0 ∧ a = 0 ∧ b = 0
  | .receiver => x = 0 ∧ g = 0 ∧ a = b + 1

def credit (k : Kind) (x : Nat) : Nat :=
  if k = .plain then x else 0

def rate (k : Kind) (z : Nat) : Nat :=
  match k with
  | .plain => 4*z
  | .active | .receiver => z
  | .dormant => 0

def incoming (k : Kind) (y : Nat) : Nat :=
  if k = .dormant then 0 else y

theorem local_balance (k : Kind) (x g a b m z : Nat)
    (hc : Local k x g a b) (h : 2*m + g ≤ x+a) :
    rate k z * m + 2*z*g ≤ 2*z*credit k x + 2*z*b := by
  cases k with
  | plain =>
    change a = b at hc
    subst b
    have hh := Nat.mul_le_mul_left (2*z) h
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm] at hh
    have he : 2*z*m*2 = 4*z*m := by rw [Nat.mul_comm _ 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [he] at hh
    simpa [rate,credit] using hh
  | active =>
    change x = 3 ∧ g = 0 ∧ 0 < a ∧ a = b at hc
    have hm : m ≤ 2*b := by omega
    have hmul := Nat.mul_le_mul_left z hm
    rw [← Nat.mul_assoc, Nat.mul_comm z 2] at hmul
    simp only [rate,credit,hc.2.1,Nat.mul_zero,Nat.add_zero]
    omega
  | dormant =>
    change x = 3 ∧ g = 0 ∧ a = 0 ∧ b = 0 at hc
    simp [rate,hc.2.1]
  | receiver =>
    change x = 0 ∧ g = 0 ∧ a = b+1 at hc
    have hm : m ≤ 2*b := by omega
    have hmul := Nat.mul_le_mul_left z hm
    rw [← Nat.mul_assoc, Nat.mul_comm z 2] at hmul
    simp only [rate,hc.2.1,Nat.mul_zero,Nat.add_zero]
    omega

def arrivals (l : List V) (y : V → V → Nat) (j : V) :=
  total l (fun i => y i j)

def usable (l : List V) (y : V → V → Nat) (k : V → Kind) (j : V) :=
  total l (fun i => incoming (k i) (y i j))

theorem balance_certificate (l : List V) (y : V → V → Nat)
    (k : V → Kind) (x g z : V → Nat)
    (hbalance : ∀ i, 2 * total l (y i) + g i ≤ x i + arrivals l y i)
    (hclass : ∀ i, Local (k i) (x i) (g i) (arrivals l y i) (usable l y k i))
    (hedge : ∀ i j, 0 < y i j → k i ≠ .dormant → 2 * z j ≤ rate (k i) (z i)) :
    total l (fun i => z i * g i) ≤ total l (fun i => z i * credit (k i) (x i)) := by
  have hc : total l (fun j => 2*z j * usable l y k j) ≤
            total l (fun i => rate (k i) (z i) * total l (y i)) := by
    unfold usable
    simp only [← total_mul]
    rw [exchange]
    apply total_mono
    intro i
    apply total_mono
    intro j
    by_cases hk : k i = .dormant
    · simp [incoming,hk]
    simp only [incoming, if_neg hk]
    by_cases hy : 0 < y i j
    · exact Nat.mul_le_mul_right (y i j) (hedge i j hy hk)
    · have hz : y i j = 0 := by omega
      simp [hz]
  have hv := total_mono l _ _ (fun i => local_balance (k i) (x i) (g i) (arrivals l y i)
    (usable l y k i) (total l (y i)) (z i) (hclass i) (hbalance i))
  rw [total_add, total_add] at hv
  have ho : total l (fun i => 2*z i*g i) ≤
            total l (fun i => 2*z i*credit (k i) (x i)) := by omega
  simp only [Nat.mul_assoc, total_mul] at ho
  omega

-- Only an upward move out of an exceptional or discounted site
-- must land in the discounted set. Downward moves are arbitrary.
def scaled (w : Nat) (discount : Bool) := if discount then w else 4*w

theorem arc_rate (k : Kind) (w v : Nat) (d e : Bool)
    (hn : k ≠ .dormant)
    (hs : k ≠ .plain → d = false)
    (hstep : (v = 2*w ∧ ((d = true ∨ k ≠ .plain) → e = true)) ∨ w = 2*v) :
    2 * scaled v e ≤ rate k (scaled w d) := by
  cases k <;> cases d <;> cases e <;> simp [scaled,rate] at * <;> omega

theorem crossing_count (ordinary ceiling count : Nat)
    (h : ordinary = 8 * ceiling)
    (hb : count * ceiling < ordinary + ceiling) : count ≤ 8 := by
  apply Nat.le_of_not_gt
  intro hf
  have h9 : 9 ≤ count := by omega
  have hi := Nat.mul_le_mul_right ceiling h9
  omega

theorem square_contradiction (p₀ b f : Nat)
    (heq : p₀ + 24 * 65536 * b + 1 = f)
    (hwin : f ≤ p₀ + 3 * 65536 * (8 * b)) : False := by omega

theorem scalar_contradiction (p₀ b f extra : Nat)
    (hb : extra < b)
    (heq : p₀ + 3 * (2097152 * b) = f + extra)
    (hwin : f ≤ p₀ + 3 * 65536 * (8 * b)) : False := by omega

end BipartiteBalance



-- Model
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


namespace BipartiteSquare

/-!
# Ordinary Graph Pebbling Model (`Model.lean`)
Core Lean 4.34.1 formalization.

Defines finite simple undirected graphs, connectivity, bipartiteness,
ordinary pebbling moves preserving all other vertices, finite reachability
(including zero moves), target solvability, upward monotonicity, disjoint-stock
superposition, exact ordinary pebbling price, Cartesian products, and universal
Graham's pebbling conjecture.
-/

/-- Finite simple undirected graph with explicit duplicate-free vertex enumeration. -/
structure Graph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  complete : ∀ v : V, v ∈ verts
  adj : V → V → Prop
  irrefl : ∀ v, ¬ adj v v
  symm : ∀ {u v}, adj u v → adj v u

/-- Walks in a graph (used for connectivity and simple paths). -/
inductive Walk {V : Type} (G : Graph V) : V → V → Prop where
  | refl (v : V) : Walk G v v
  | step {u v w : V} : G.adj u v → Walk G v w → Walk G u w

theorem Walk.trans {V : Type} {G : Graph V} {u v w : V}
    (h1 : Walk G u v) (h2 : Walk G v w) : Walk G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Walk.step hadj (ih h2)

theorem Walk.symm {V : Type} {G : Graph V} {u v : V}
    (h : Walk G u v) : Walk G v u := by
  induction h with
  | refl v => exact Walk.refl v
  | step hadj _ ih => exact ih.trans (Walk.step (G.symm hadj) (Walk.refl _))

/-- A graph is connected if every pair of vertices is joined by a walk. -/
def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, Walk G u v

/-- A graph is bipartite if it admits a proper 2-coloring. -/
def Bipartite {V : Type} (G : Graph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, G.adj u v → col u ≠ col v

/-- A pebble configuration (board) assigns a natural number of pebbles to each vertex. -/
abbrev Board (V : Type) := V → Nat

/-- Total mass of a board, defined directly using `BipartiteBalance.total` over `G.verts`. -/
def mass {V : Type} (G : Graph V) (C : Board V) : Nat :=
  BipartiteBalance.total G.verts C

/-- Pointwise board addition, comparison, and indicator board. -/
def boardAdd {V : Type} (A B : Board V) : Board V := fun v => A v + B v
def boardLe {V : Type} (A B : Board V) : Prop := ∀ v, A v ≤ B v

/-- One ordinary legal pebbling move along an edge `u ~ v`, preserving all other counts. -/
inductive Step {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | move {C C' : Board V} (u v : V)
      (hadj : G.adj u v)
      (hge : 2 ≤ C u)
      (hu : C' u = C u - 2)
      (hv : C' v = C v + 1)
      (hother : ∀ w, w ≠ u → w ≠ v → C' w = C w) :
      Step G C C'

/-- Arbitrary finite legal pebbling sequence (including zero moves). -/
inductive Reach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (C : Board V) : Reach G C C
  | step {C₁ C₂ C₃ : Board V} : Step G C₁ C₂ → Reach G C₂ C₃ → Reach G C₁ C₃

theorem Reach.single {V : Type} {G : Graph V} {C₁ C₂ : Board V}
    (h : Step G C₁ C₂) : Reach G C₁ C₂ :=
  Reach.step h (Reach.refl _)

theorem Reach.trans {V : Type} {G : Graph V} {C₁ C₂ C₃ : Board V}
    (h1 : Reach G C₁ C₂) (h2 : Reach G C₂ C₃) : Reach G C₁ C₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Reach.step hs (ih h2)

/-- A board `C` solves target `t` if some reachable board places at least one pebble on `t`. -/
def Solves {V : Type} (G : Graph V) (C : Board V) (t : V) : Prop :=
  ∃ C', Reach G C C' ∧ 1 ≤ C' t

/-- Adding an untouched surplus board preserves single legal steps. -/
theorem Step.add_right {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Step G C₁ C₂) : Step G (boardAdd C₁ S) (boardAdd C₂ S) := by
  cases h with
  | move u v hadj hge hu hv hother =>
    refine Step.move u v hadj ?_ ?_ ?_ ?_
    · simp only [boardAdd]; omega
    · simp only [boardAdd]; omega
    · simp only [boardAdd]; omega
    · intro w hwu hwv
      simp only [boardAdd, hother w hwu hwv]

/-- Adding an untouched surplus board preserves arbitrary finite reachability. -/
theorem Reach.add_right {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Reach G C₁ C₂) : Reach G (boardAdd C₁ S) (boardAdd C₂ S) := by
  induction h with
  | refl _ => exact Reach.refl _
  | step hs _ ih => exact Reach.step (hs.add_right) ih

theorem Reach.add_left {V : Type} {G : Graph V} {C₁ C₂ S : Board V}
    (h : Reach G C₁ C₂) : Reach G (boardAdd S C₁) (boardAdd S C₂) := by
  have hcomm : ∀ A B : Board V, boardAdd A B = boardAdd B A := by
    intro A B; funext x; simp [boardAdd, Nat.add_comm]
  rw [hcomm S C₁, hcomm S C₂]
  exact h.add_right

/-- Superposition of two independent legal plays on disjoint sub-stocks. -/
theorem Reach.superpose {V : Type} {G : Graph V} {A₁ A₂ B₁ B₂ : Board V}
    (hA : Reach G A₁ A₂) (hB : Reach G B₁ B₂) :
    Reach G (boardAdd A₁ B₁) (boardAdd A₂ B₂) :=
  (hA.add_right).trans (hB.add_left)

/-- Upward monotonicity of reachability: a pointwise larger board can replicate any play. -/
theorem Reach.mono {V : Type} {G : Graph V} {C₁ C₂ C₁' : Board V}
    (hle : boardLe C₁ C₂) (hr : Reach G C₁ C₁') :
    ∃ C₂', Reach G C₂ C₂' ∧ boardLe C₁' C₂' := by
  let S : Board V := fun v => C₂ v - C₁ v
  have heq : boardAdd C₁ S = C₂ := by
    funext v
    have hv := hle v
    simp only [boardAdd, S]
    omega
  refine ⟨boardAdd C₁' S, ?_, ?_⟩
  · rw [← heq]
    exact hr.add_right
  · intro v
    simp only [boardAdd]
    omega

/-- Upward monotonicity of target solvability. -/
theorem solves_mono {V : Type} {G : Graph V} {C₁ C₂ : Board V} {t : V}
    (hle : boardLe C₁ C₂) (hs : Solves G C₁ t) : Solves G C₂ t := by
  rcases hs with ⟨C₁', hr, ht⟩
  rcases hr.mono hle with ⟨C₂', hr', hle'⟩
  exact ⟨C₂', hr', Nat.le_trans ht (hle' t)⟩

/-- Helper lemmas for `BipartiteBalance.total`. -/
theorem total_nil {V : Type} (f : V → Nat) :
    BipartiteBalance.total [] f = 0 := rfl

theorem total_cons {V : Type} (a : V) (t : List V) (f : V → Nat) :
    BipartiteBalance.total (a :: t) f = f a + BipartiteBalance.total t f := rfl

theorem total_zero {V : Type} (l : List V) :
    BipartiteBalance.total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [total_cons, ih]

theorem total_le_total {V : Type} (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    BipartiteBalance.total l f ≤ BipartiteBalance.total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [total_cons, total_cons]
    have ha := h a (List.Mem.head t)
    have ht := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem total_congr {V : Type} (l : List V) (f g : V → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    BipartiteBalance.total l f = BipartiteBalance.total l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, total_cons, h a (List.Mem.head t),
      ih (fun x hx => h x (List.Mem.tail a hx))]

theorem total_append {V : Type} (l₁ l₂ : List V) (f : V → Nat) :
    BipartiteBalance.total (l₁ ++ l₂) f = BipartiteBalance.total l₁ f + BipartiteBalance.total l₂ f := by
  induction l₁ with
  | nil => rw [List.nil_append, total_nil, Nat.zero_add]
  | cons a t ih =>
    rw [List.cons_append, total_cons, total_cons, ih, Nat.add_assoc]

theorem total_map {V W : Type} (l : List V) (φ : V → W) (f : W → Nat) :
    BipartiteBalance.total (l.map φ) f = BipartiteBalance.total l (fun x => f (φ x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, total_cons, total_cons, ih]

theorem total_flatMap {V W : Type} (l : List V) (g : V → List W) (f : W → Nat) :
    BipartiteBalance.total (l.flatMap g) f = BipartiteBalance.total l (fun x => BipartiteBalance.total (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, total_append, total_cons, ih]

theorem total_eq_zero_of_all_zero {V : Type} (l : List V) (f : V → Nat)
    (h : ∀ x ∈ l, f x = 0) : BipartiteBalance.total l f = 0 := by
  rw [total_congr l f (fun _ => 0) h, total_zero]

theorem single_le_total {V : Type} {l : List V} {v : V} (hv : v ∈ l) (f : V → Nat) :
    f v ≤ BipartiteBalance.total l f := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rw [total_cons]
    cases hv with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

/-- Exact value of `BipartiteBalance.total` on a duplicate-free list when `f` vanishes off `v`. -/
theorem total_ite_eq {V : Type} [DecidableEq V] {l : List V}
    (hnodup : l.Nodup) {v : V} (hv : v ∈ l) (c : Nat) :
    BipartiteBalance.total l (fun x => if x = v then c else 0) = c := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not_in, htnodup⟩
    rw [total_cons]
    cases hv with
    | head =>
      have hrest : BipartiteBalance.total t (fun x => if x = v then c else 0) = 0 := by
        apply total_eq_zero_of_all_zero
        intro x hx
        have hne : x ≠ v := fun h => ha_not_in (h ▸ hx)
        simp [hne]
      simp [hrest]
    | tail _ hmem =>
      have hne : a ≠ v := fun h => ha_not_in (h ▸ hmem)
      simp only [hne, ite_false, Nat.zero_add]
      exact ih htnodup hmem

/-- Counting elements satisfying a decidable predicate on a list equals `BipartiteBalance.total` of 0/1. -/
theorem total_const_one {V : Type} (l : List V) :
    BipartiteBalance.total l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [total_cons, ih, List.length_cons, Nat.add_comm]

theorem total_scale_right {V : Type} (l : List V) (f : V → Nat) (c : Nat) :
    BipartiteBalance.total l (fun x => f x * c) = BipartiteBalance.total l f * c := by
  induction l with
  | nil => rw [total_nil, total_nil, Nat.zero_mul]
  | cons a t ih => rw [total_cons, total_cons, ih, Nat.add_mul]

/-- Decreasing total mass by dropping excess pebbles (used to relate `≥ P` and `= P`). -/
theorem exists_subboard_of_le_mass {V : Type} [DecidableEq V]
    (l : List V) (hnodup : l.Nodup) (C : Board V) (M : Nat)
    (hM : M ≤ BipartiteBalance.total l C) :
    ∃ C' : Board V, boardLe C' C ∧
      (∀ v, v ∉ l → C' v = 0) ∧
      BipartiteBalance.total l C' = M := by
  induction l generalizing M with
  | nil =>
    rw [total_nil] at hM
    have hM0 : M = 0 := by omega
    subst hM0
    refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, rfl⟩
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, htnodup⟩
    rw [total_cons] at hM
    let mA := min M (C a)
    let mT := M - mA
    have hmT : mT ≤ BipartiteBalance.total t C := by omega
    rcases ih htnodup mT hmT with ⟨C_t, hle_t, hzero_t, htot_t⟩
    refine ⟨fun v => if v = a then mA else C_t v, ?_, ?_, ?_⟩
    · intro v
      by_cases hva : v = a
      · subst hva; simp only [ite_true]; omega
      · simp only [hva, ite_false]; exact hle_t v
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ List.Mem.head t)
      have hvt : v ∉ t := fun h => hv (List.Mem.tail a h)
      simp only [hva, ite_false]
      exact hzero_t v hvt
    · rw [total_cons]
      simp only [ite_true]
      have hcongr : BipartiteBalance.total t (fun v => if v = a then mA else C_t v) = BipartiteBalance.total t C_t := by
        apply total_congr
        intro x hx
        have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
        simp [hxa]
      rw [hcongr, htot_t]
      omega

/-- `HasUpperPrice G P` means every board of mass at least `P` solves every target. -/
def HasUpperPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  ∀ (C : Board V) (t : V), P ≤ mass G C → Solves G C t

/-- Equivalent exact-mass characterization of `HasUpperPrice`. -/
theorem hasUpperPrice_of_exact {V : Type} [DecidableEq V] {G : Graph V} {P : Nat}
    (h : ∀ (C : Board V) (t : V), mass G C = P → Solves G C t) :
    HasUpperPrice G P := by
  intro C t hle
  rcases exists_subboard_of_le_mass G.verts G.nodup C P hle with ⟨C', hC'le, _, hmass⟩
  exact solves_mono hC'le (h C' t hmass)

/-- Exact ordinary pebbling number `π(G) = P`: every mass `≥ P` solves every target,
    and some board of mass `P - 1` fails to solve some target. -/
def HasExactPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  1 ≤ P ∧ HasUpperPrice G P ∧ ∃ (C : Board V) (t : V), mass G C + 1 = P ∧ ¬ Solves G C t

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact ha (hinj x a hfx ▸ hx)

/-- Cartesian product `G □ H` of two finite simple graphs. -/
def Cart {V W : Type} (G : Graph V) (H : Graph W) : Graph (V × W) where
  verts := G.verts.flatMap (fun u => H.verts.map (fun v => (u, v)))
  nodup := by
    have aux : ∀ (l₁ : List V) (l₂ : List W), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap (fun u => l₂.map (fun v => (u, v)))).Nodup := by
      intro l₁ l₂ h₁ h₂
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at h₁
        rcases h₁ with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih ht, ?_⟩
        · exact nodup_map_inj (fun x y hxy => (Prod.mk.inj hxy).2) h₂
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨v₁, _, rfl⟩
          rcases hy with ⟨u₂, hu₂, hmem⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨v₂, _, hpair⟩
          have hu : u₂ = a := (Prod.mk.inj hpair).1
          exact ha (hu ▸ hu₂)
    exact aux G.verts H.verts G.nodup H.nodup
  complete := by
    intro ⟨u, v⟩
    rw [List.mem_flatMap]
    refine ⟨u, G.complete u, ?_⟩
    rw [List.mem_map]
    exact ⟨v, H.complete v, rfl⟩
  adj := fun p q => (p.1 = q.1 ∧ H.adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.adj p.1 q.1)
  irrefl := by
    intro ⟨u, v⟩ h
    rcases h with ⟨_, hh⟩ | ⟨_, hg⟩
    · exact H.irrefl v hh
    · exact G.irrefl u hg
  symm := by
    intro p q h
    rcases h with ⟨h1, hh⟩ | ⟨h2, hg⟩
    · exact Or.inl ⟨h1.symm, H.symm hh⟩
    · exact Or.inr ⟨h2.symm, G.symm hg⟩

theorem Cart.walk_left {V W : Type} {G : Graph V} {H : Graph W}
    {u₁ u₂ : V} (v : W) (hw : Walk G u₁ u₂) : Walk (Cart G H) (u₁, v) (u₂, v) := by
  induction hw with
  | refl u => exact Walk.refl (u, v)
  | @step a b c hadj _ ih =>
    exact Walk.step (v := (b, v)) (Or.inr ⟨rfl, hadj⟩) ih

theorem Cart.walk_right {V W : Type} {G : Graph V} {H : Graph W}
    (u : V) {v₁ v₂ : W} (hw : Walk H v₁ v₂) : Walk (Cart G H) (u, v₁) (u, v₂) := by
  induction hw with
  | refl v => exact Walk.refl (u, v)
  | @step a b c hadj _ ih =>
    exact Walk.step (v := (u, b)) (Or.inl ⟨rfl, hadj⟩) ih

theorem Cart.connected {V W : Type} {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) : Connected (Cart G H) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  exact (Cart.walk_left v₁ (hG u₁ u₂)).trans (Cart.walk_right u₂ (hH v₁ v₂))

theorem Cart.bipartite {V W : Type} {G : Graph V} {H : Graph W}
    (hG : Bipartite G) (hH : Bipartite H) : Bipartite (Cart G H) := by
  rcases hG with ⟨cG, hcG⟩
  rcases hH with ⟨cH, hcH⟩
  refine ⟨fun p => xor (cG p.1) (cH p.2), ?_⟩
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hadj
  rcases hadj with ⟨h1, hHadj⟩ | ⟨h2, hGadj⟩
  · subst h1
    have hne := hcH v₁ v₂ hHadj
    cases cG u₁ <;> cases cH v₁ <;> cases cH v₂ <;> simp_all
  · subst h2
    have hne := hcG u₁ u₂ hGadj
    cases cG u₁ <;> cases cG u₂ <;> cases cH v₁ <;> simp_all

/-- Ordinary universal Graham's pebbling conjecture for all finite connected graphs. -/
def UniversalGraham : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (P Q : Nat),
    Connected G → Connected H →
    HasUpperPrice G P → HasUpperPrice H Q →
    HasUpperPrice (Cart G H) (P * Q)

/-- Specialization of Graham's conjecture to Cartesian squares of identical connected bipartite graphs. -/
def UniversalGrahamSquareBipartite : Prop :=
  ∀ (V : Type) (G : Graph V) (P : Nat),
    Connected G → Bipartite G → HasUpperPrice G P →
    HasUpperPrice (Cart G G) (P * P)

theorem universalGraham_implies_square_bipartite :
    UniversalGraham → UniversalGrahamSquareBipartite := by
  intro h V G P hconn _ hP
  exact h V V G G P P hconn hconn hP hP

/-- Refutation bridge: exhibiting one finite connected bipartite graph `G` with
    `HasUpperPrice G P` and a losing board of mass `≥ P * P` on `Cart G G`
    refutes both `UniversalGrahamSquareBipartite` and `UniversalGraham`. -/
theorem refute_graham_from_square_witness {V : Type} (G : Graph V) (P : Nat)
    (hconn : Connected G) (hbip : Bipartite G) (hprice : HasUpperPrice G P)
    (X : Board (V × V)) (t : V × V)
    (hmass : P * P ≤ mass (Cart G G) X)
    (hlose : ¬ Solves (Cart G G) X t) :
    ¬ UniversalGrahamSquareBipartite ∧ ¬ UniversalGraham := by
  have h1 : ¬ UniversalGrahamSquareBipartite := by
    intro hG
    exact hlose (hG V G P hconn hbip hprice X t hmass)
  exact ⟨h1, fun h => h1 (universalGraham_implies_square_bipartite h)⟩

end BipartiteSquare


-- PlayBalance
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


namespace BipartiteSquare

/-!
# Play-to-Flow Balance, Weight Dissipation, and Crossing Bound (`PlayBalance.lean`)
Core Lean 4.34.1 formalization.

Bridges arbitrary finite legal pebbling plays (`Reach G X X_end`) to:
1. Exact nonnegative integer arc counts `y : V → V → Nat` supported on real graph edges,
   satisfying exact conservation `X_end i + 2 * out_i = X i + in_i` (yielding `BipartiteBalance` `hbalance`).
2. Exact rank-weight dissipation `Φ(X_end) + 3 * downLoss = Φ(X)` for any ±1-ranked graph.
3. Immediate lower-bound criterion (`Φ(X) < 2^(rank t) → ¬ Solves G X t`).
4. Zero downward moves departing at rank `≥ d - 3` and at most `8` crossing moves into
   `{rank ≥ d - 3}` (directly instantiating `BipartiteBalance.crossing_count`).
-/

/-- Exact `BipartiteBalance.total` linearity for pointwise sum. -/
theorem total_add_fn {V : Type} (l : List V) (f g : V → Nat) :
    BipartiteBalance.total l (fun x => f x + g x) = BipartiteBalance.total l f + BipartiteBalance.total l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total_cons, total_cons, total_cons, ih]
    omega

/-- Incrementing one arc `(u, v)` adds `1` to `out u`, `1` to `in v`, and `0` elsewhere. -/
def arcInc {V : Type} [DecidableEq V] (y : V → V → Nat) (u v : V) : V → V → Nat :=
  fun a b => y a b + if a = u ∧ b = v then 1 else 0

theorem total_arcInc_out {V : Type} [DecidableEq V] {l : List V} (hnodup : l.Nodup)
    (y : V → V → Nat) {u v : V} (hv : v ∈ l) (i : V) :
    BipartiteBalance.total l (arcInc y u v i) =
      BipartiteBalance.total l (y i) + (if i = u then 1 else 0) := by
  change BipartiteBalance.total l (fun b => y i b + if i = u ∧ b = v then 1 else 0) = _
  rw [total_add_fn]
  by_cases hiu : i = u
  · subst hiu
    simp only [true_and, ite_true]
    rw [total_ite_eq hnodup hv 1]
  · simp only [hiu, false_and, ite_false]
    rw [total_zero]

theorem total_scale_left {V : Type} (l : List V) (c : Nat) (f : V → Nat) :
    BipartiteBalance.total l (fun x => c * f x) = c * BipartiteBalance.total l f := by
  induction l with
  | nil => rw [total_nil, total_nil, Nat.mul_zero]
  | cons a t ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem arrivals_arcInc {V : Type} [DecidableEq V] {l : List V} (hnodup : l.Nodup)
    (y : V → V → Nat) {u v : V} (hu : u ∈ l) (i : V) :
    BipartiteBalance.arrivals l (arcInc y u v) i =
      BipartiteBalance.arrivals l y i + (if i = v then 1 else 0) := by
  change BipartiteBalance.total l (fun a => y a i + if a = u ∧ i = v then 1 else 0) = _
  rw [total_add_fn]
  by_cases hiv : i = v
  · subst hiv
    simp only [and_true, ite_true]
    rw [total_ite_eq hnodup hu 1]
    rfl
  · simp only [hiv, and_false, ite_false]
    rw [total_zero]
    rfl

/-- Extract exact edge-supported nonnegative integer move counts from any `Reach G X X_end`. -/
theorem reach_to_arc_counts {V : Type} [DecidableEq V] {G : Graph V} {X X_end : Board V}
    (hr : Reach G X X_end) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) := by
  induction hr with
  | refl C =>
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro u v h; exact absurd h (Nat.lt_irrefl 0)
    · intro i
      simp only [BipartiteBalance.arrivals, total_zero, Nat.mul_zero, Nat.add_zero]
  | @step C₁ C₂ C₃ hs _ ih =>
    rcases ih with ⟨y, hsupp, hcons⟩
    cases hs with
    | move u v hadj hge hu hv hother =>
      refine ⟨arcInc y u v, ?_, ?_⟩
      · intro a b hpos
        simp only [arcInc] at hpos
        by_cases hab : a = u ∧ b = v
        · rcases hab with ⟨rfl, rfl⟩; exact hadj
        · simp only [hab, ite_false, Nat.add_zero] at hpos
          exact hsupp a b hpos
      · intro i
        have hci := hcons i
        rw [total_arcInc_out G.nodup y (G.complete v) i,
            arrivals_arcInc G.nodup y (G.complete u) i]
        have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
        by_cases hiu : i = u
        · subst hiu
          simp only [ite_true, huv, ite_false]
          omega
        · by_cases hiv : i = v
          · subst hiv
            simp only [hiu, ite_false, ite_true]
            omega
          · simp only [hiu, hiv, ite_false]
            have ho := hother i hiu hiv
            omega

/-- Any `Reach G X X_end` hitting `t` yields `BipartiteBalance` `hbalance` for `g i := if i = t then 1 else 0`. -/
theorem hbalance_of_reach {V : Type} [DecidableEq V] {G : Graph V} {X X_end : Board V} {t : V}
    (hr : Reach G X X_end) (ht : 1 ≤ X_end t) :
    ∃ y : V → V → Nat,
      (∀ u v, 0 < y u v → G.adj u v) ∧
      (∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) ∧
      (∀ i, 2 * BipartiteBalance.total G.verts (y i) + (if i = t then 1 else 0) ≤
            X i + BipartiteBalance.arrivals G.verts y i) := by
  rcases reach_to_arc_counts hr with ⟨y, hsupp, hcons⟩
  refine ⟨y, hsupp, hcons, ?_⟩
  intro i
  have hci := hcons i
  by_cases hit : i = t
  · subst hit; simp only [ite_true]; omega
  · simp only [hit, ite_false]; omega

/-- Rank function where every edge changes rank by `±1`. -/
def ValidRank {V : Type} (G : Graph V) (rank : V → Nat) : Prop :=
  ∀ u v, G.adj u v → rank v = rank u + 1 ∨ rank u = rank v + 1

/-- Total rank weight `Φ(C) = ∑_v C(v) · 2^(rank v)`. -/
def rankWeight {V : Type} (G : Graph V) (rank : V → Nat) (C : Board V) : Nat :=
  BipartiteBalance.total G.verts (fun v => C v * 2 ^ rank v)

/-- Weighted count of downward moves `∑_{rank u = rank v + 1} y(u, v) · 2^(rank v)`. -/
def downLoss {V : Type} (G : Graph V) (rank : V → Nat) (y : V → V → Nat) : Nat :=
  BipartiteBalance.total G.verts (fun u =>
    BipartiteBalance.total G.verts (fun v => if rank u = rank v + 1 then y u v * 2 ^ rank v else 0))

/-- Exact rank-weight conservation with `3 · downLoss` dissipation. -/
theorem rankWeight_dissipation {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat}
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i) :
    rankWeight G rank X_end + 3 * downLoss G rank y = rankWeight G rank X := by
  have hrow : ∀ i,
      X_end i * 2 ^ rank i + BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i)) =
      X i * 2 ^ rank i + BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i) := by
    intro i
    have hci := hcons i
    have hmul : (X_end i + 2 * BipartiteBalance.total G.verts (y i)) * 2 ^ rank i =
                (X i + BipartiteBalance.arrivals G.verts y i) * 2 ^ rank i := congrArg (· * 2 ^ rank i) hci
    rw [Nat.add_mul, Nat.add_mul] at hmul
    have hl : 2 * BipartiteBalance.total G.verts (y i) * 2 ^ rank i =
              BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i)) := by
      rw [total_scale_right G.verts (y i) (2 * 2 ^ rank i)]
      rw [Nat.mul_comm 2 (BipartiteBalance.total G.verts (y i)), Nat.mul_assoc]
    have hr' : BipartiteBalance.arrivals G.verts y i * 2 ^ rank i =
               BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i) := by
      simp only [BipartiteBalance.arrivals]
      rw [total_scale_right]
    rw [hl, hr'] at hmul
    exact hmul
  have hsum :
      BipartiteBalance.total G.verts (fun i => X_end i * 2 ^ rank i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i))) =
      BipartiteBalance.total G.verts (fun i => X i * 2 ^ rank i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i)) := by
    rw [← total_add_fn, ← total_add_fn]
    exact total_congr G.verts _ _ (fun i _ => hrow i)
  have hexch :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * 2 ^ rank i)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * 2 ^ rank j)) :=
    (BipartiteBalance.exchange G.verts G.verts (fun i j => y i j * 2 ^ rank j)).symm
  rw [hexch] at hsum
  have hdiff :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * 2 ^ rank i))) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * 2 ^ rank j)) +
        3 * downLoss G rank y := by
    simp only [downLoss]
    rw [← total_scale_left G.verts 3]
    rw [← total_add_fn]
    apply total_congr
    intro i _
    rw [← total_scale_left G.verts 3]
    rw [← total_add_fn]
    apply total_congr
    intro j _
    by_cases hy : y i j = 0
    · simp [hy]
    · have hpos : 0 < y i j := by omega
      have hadj := hsupp i j hpos
      rcases hrank i j hadj with hup | hdn
      · have hne : ¬ (rank i = rank j + 1) := by omega
        simp only [hne, ite_false, Nat.mul_zero, Nat.add_zero]
        rw [hup, Nat.pow_succ]
        rw [Nat.mul_comm (2 ^ rank i) 2]
      · simp only [hdn, ite_true]
        rw [Nat.pow_succ]
        have hcalc : 2 * (2 ^ rank j * 2) = 2 ^ rank j + 3 * 2 ^ rank j := by omega
        calc y i j * (2 * (2 ^ rank j * 2))
            = y i j * (2 ^ rank j + 3 * 2 ^ rank j) := by rw [hcalc]
          _ = y i j * 2 ^ rank j + y i j * (3 * 2 ^ rank j) := Nat.mul_add _ _ _
          _ = y i j * 2 ^ rank j + 3 * (y i j * 2 ^ rank j) := by
              congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (y i j) 3, Nat.mul_assoc]
  simp only [rankWeight]
  rw [hdiff] at hsum
  omega

/-- Single-graph or product lower bound: if `Φ(X) < 2^(rank t)` then `X` cannot solve `t`. -/
theorem not_solves_of_rankWeight_lt {V : Type} [DecidableEq V] {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X : Board V} {t : V}
    (hlt : rankWeight G rank X < 2 ^ rank t) : ¬ Solves G X t := by
  rintro ⟨X_end, hr, ht⟩
  rcases reach_to_arc_counts hr with ⟨y, hsupp, hcons⟩
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  have hge : 2 ^ rank t ≤ rankWeight G rank X_end := by
    have h1 : X_end t * 2 ^ rank t ≤ rankWeight G rank X_end :=
      single_le_total (G.complete t) (fun v => X_end v * 2 ^ rank v)
    have h2 : 1 * 2 ^ rank t ≤ X_end t * 2 ^ rank t := Nat.mul_le_mul_right _ ht
    omega
  omega

/-- No downward move departs from `{rank ≥ d - 3}` when `Φ(X) < 2^d + 2^(d - 3)` and `2^d ≤ Φ(X_end)`. -/
theorem no_downward_from_high {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < 2 ^ d + 2 ^ (d - 3))
    (hEnd : 2 ^ d ≤ rankWeight G rank X_end) :
    ∀ u v, d - 3 ≤ rank u → rank u = rank v + 1 → y u v = 0 := by
  intro u v hru hdn
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  have hterm : y u v * 2 ^ rank v ≤ downLoss G rank y := by
    have h1 : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) ≤
              BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) :=
      single_le_total (G.complete v) (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0)
    have h2 : BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) ≤
              downLoss G rank y :=
      single_le_total (G.complete u) (fun i =>
        BipartiteBalance.total G.verts (fun j => if rank i = rank j + 1 then y i j * 2 ^ rank j else 0))
    have h1' : y u v * 2 ^ rank v ≤
               BipartiteBalance.total G.verts (fun j => if rank u = rank j + 1 then y u j * 2 ^ rank j else 0) := by
      have hite : (if rank u = rank v + 1 then y u v * 2 ^ rank v else 0) = y u v * 2 ^ rank v := by
        simp only [hdn, ite_true]
      rw [← hite]
      exact h1
    exact Nat.le_trans h1' h2
  have hpow : 2 ^ (d - 4) ≤ 2 ^ rank v := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (d - 3) = 2 * 2 ^ (d - 4) := by
    have heq : d - 3 = (d - 4) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  by_cases hy : y u v = 0
  · exact hy
  · have hge1 : 1 ≤ y u v := by omega
    have hmul : 2 ^ (d - 4) ≤ y u v * 2 ^ rank v := by
      calc 2 ^ (d - 4) = 1 * 2 ^ (d - 4) := (Nat.one_mul _).symm
        _ ≤ y u v * 2 ^ rank v := Nat.mul_le_mul hge1 hpow
    have h3 : 3 * 2 ^ (d - 4) ≤ 3 * downLoss G rank y := Nat.mul_le_mul_left 3 (Nat.le_trans hmul hterm)
    omega

/-- Total integer moves crossing from rank `d - 4` to rank `d - 3`. -/
def crossTotal {V : Type} (G : Graph V) (rank : V → Nat) (d : Nat) (y : V → V → Nat) : Nat :=
  BipartiteBalance.total G.verts (fun u =>
    if rank u = d - 4 then
      BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0)
    else 0)

/-- Crossing count into `{rank ≥ d - 3}` is at most `8`, directly invoking `BipartiteBalance.crossing_count`. -/
theorem crossTotal_le_eight {V : Type} {G : Graph V} {rank : V → Nat}
    (hrank : ValidRank G rank) {X X_end : Board V} {y : V → V → Nat} {d : Nat}
    (hd : 4 ≤ d)
    (hsupp : ∀ u v, 0 < y u v → G.adj u v)
    (hcons : ∀ i, X_end i + 2 * BipartiteBalance.total G.verts (y i) = X i + BipartiteBalance.arrivals G.verts y i)
    (hX : rankWeight G rank X < 2 ^ d + 2 ^ (d - 3))
    (hEnd : 2 ^ d ≤ rankWeight G rank X_end)
    (hXhigh : ∀ v, d - 3 ≤ rank v → X v = 0) :
    crossTotal G rank d y ≤ 8 := by
  have hnodn := no_downward_from_high hrank hd hsupp hcons hX hEnd
  have hdiss := rankWeight_dissipation hrank hsupp hcons
  -- Restricted weight sum on H = {i : d - 3 ≤ rank i}
  let inH : V → Nat := fun i => if d - 3 ≤ rank i then 2 ^ rank i else 0
  have hrowH : ∀ i,
      X_end i * inH i + BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) =
      X i * inH i + BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
    intro i
    have hci := hcons i
    have hmul : (X_end i + 2 * BipartiteBalance.total G.verts (y i)) * inH i =
                (X i + BipartiteBalance.arrivals G.verts y i) * inH i := congrArg (· * inH i) hci
    rw [Nat.add_mul, Nat.add_mul] at hmul
    have hl : 2 * BipartiteBalance.total G.verts (y i) * inH i =
              BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i)) := by
      rw [total_scale_right G.verts (y i) (2 * inH i)]
      rw [Nat.mul_comm 2 (BipartiteBalance.total G.verts (y i)), Nat.mul_assoc]
    have hr' : BipartiteBalance.arrivals G.verts y i * inH i =
               BipartiteBalance.total G.verts (fun j => y j i * inH i) := by
      simp only [BipartiteBalance.arrivals]
      rw [total_scale_right]
    rw [hl, hr'] at hmul
    exact hmul
  have hsumH :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) =
      BipartiteBalance.total G.verts (fun i => X i * inH i) +
        BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) := by
    rw [← total_add_fn, ← total_add_fn]
    exact total_congr G.verts _ _ (fun i _ => hrowH i)
  have hXzero : BipartiteBalance.total G.verts (fun i => X i * inH i) = 0 := by
    apply total_eq_zero_of_all_zero
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, hXhigh i hi, Nat.zero_mul]
    · simp only [hi, ite_false, Nat.mul_zero]
  have hexchH :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y j i * inH i)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) :=
    (BipartiteBalance.exchange G.verts G.verts (fun i j => y i j * inH j)).symm
  rw [hXzero, Nat.zero_add, hexchH] at hsumH
  -- Compare arc-by-arc: y i j * inH j = y i j * (2 * inH i) + (entering term)
  have harc :
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * inH j)) =
      BipartiteBalance.total G.verts (fun i => BipartiteBalance.total G.verts (fun j => y i j * (2 * inH i))) +
        crossTotal G rank d y * 2 ^ (d - 3) := by
    simp only [crossTotal]
    rw [← total_scale_right]
    rw [← total_add_fn]
    apply total_congr
    intro i _
    have hinner :
        (if rank i = d - 4 then BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y i v else 0) else 0) * 2 ^ (d - 3) =
        BipartiteBalance.total G.verts (fun j => if rank i = d - 4 ∧ rank j = d - 3 then y i j * 2 ^ (d - 3) else 0) := by
      by_cases hi : rank i = d - 4
      · simp only [hi, ite_true, true_and]
        rw [← total_scale_right]
        apply total_congr
        intro j _
        by_cases hj : rank j = d - 3
        · simp only [hj, ite_true]
        · simp only [hj, ite_false, Nat.zero_mul]
      · simp only [hi, ite_false, false_and, Nat.zero_mul]
        exact (total_zero G.verts).symm
    rw [hinner, ← total_add_fn]
    apply total_congr
    intro j _
    by_cases hy : y i j = 0
    · simp [hy]
    · have hadj := hsupp i j (by omega)
      rcases hrank i j hadj with hup | hdn
      · -- Upward move: rank j = rank i + 1
        by_cases hiH : d - 3 ≤ rank i
        · have hjH : d - 3 ≤ rank j := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_true, ite_false, Nat.add_zero]
          rw [hup, Nat.pow_succ, Nat.mul_comm (2 ^ rank i) 2]
        · by_cases hjH : d - 3 ≤ rank j
          · have hi4 : rank i = d - 4 := by omega
            have hj3 : rank j = d - 3 := by omega
            simp only [inH, hiH, hjH, ite_true, ite_false, Nat.mul_zero, Nat.zero_add]
            rw [hi4, hj3]
            simp only [and_self, ite_true]
          · have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
            simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
      · -- Downward move: rank i = rank j + 1
        by_cases hiH : d - 3 ≤ rank i
        · exact absurd (hnodn i j hiH hdn) hy
        · have hjH : ¬ (d - 3 ≤ rank j) := by omega
          have hne : ¬ (rank i = d - 4 ∧ rank j = d - 3) := by omega
          simp only [inH, hiH, hjH, hne, ite_false, Nat.mul_zero, Nat.add_zero]
  have hweight_eq :
      BipartiteBalance.total G.verts (fun i => X_end i * inH i) = crossTotal G rank d y * 2 ^ (d - 3) := by
    rw [harc] at hsumH
    omega
  have hle_end : BipartiteBalance.total G.verts (fun i => X_end i * inH i) ≤ rankWeight G rank X_end := by
    apply total_le_total
    intro i _
    simp only [inH]
    by_cases hi : d - 3 ≤ rank i
    · simp only [hi, ite_true, Nat.le_refl]
    · simp only [hi, ite_false, Nat.mul_zero, Nat.zero_le]
  have hlt : crossTotal G rank d y * 2 ^ (d - 3) < 2 ^ d + 2 ^ (d - 3) := by omega
  have hord : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have heq : d = (d - 3) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]
    rfl
  exact BipartiteBalance.crossing_count (2 ^ d) (2 ^ (d - 3)) (crossTotal G rank d y) hord hlt

/-- Distinct crossing-source vertices with `rank u = d - 4` having at least one positive arc to rank `d - 3`. -/
def crossingSources {V : Type} (G : Graph V) (rank : V → Nat) (d : Nat) (y : V → V → Nat) : List V :=
  G.verts.filter (fun u =>
    decide (rank u = d - 4 ∧ 0 < BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0)))

theorem crossingSources_length_le_crossTotal {V : Type} (G : Graph V) (rank : V → Nat)
    (d : Nat) (y : V → V → Nat) :
    (crossingSources G rank d y).length ≤ crossTotal G rank d y := by
  unfold crossingSources crossTotal
  let p : V → Bool := fun u =>
    decide (rank u = d - 4 ∧ 0 < BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0))
  let f : V → Nat := fun u =>
    if rank u = d - 4 then BipartiteBalance.total G.verts (fun v => if rank v = d - 3 then y u v else 0) else 0
  have aux : ∀ l : List V, (l.filter p).length ≤ BipartiteBalance.total l f := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      rw [List.filter_cons, total_cons]
      by_cases hpa : p a = true
      · simp only [hpa, ite_true, List.length_cons]
        have h1 : 1 ≤ f a := by
          simp only [p, decide_eq_true_eq] at hpa
          simp only [f, hpa.1, ite_true]
          exact hpa.2
        omega
      · simp only [Bool.not_eq_true] at hpa
        simp only [hpa, Bool.false_eq_true, ite_false]
        omega
  exact aux G.verts

theorem mem_crossingSources_of_arc {V : Type} (G : Graph V) (rank : V → Nat)
    (d : Nat) (y : V → V → Nat) {u v : V}
    (hu : rank u = d - 4) (hv : rank v = d - 3) (hpos : 0 < y u v) :
    u ∈ crossingSources G rank d y := by
  unfold crossingSources
  rw [List.mem_filter]
  refine ⟨G.complete u, ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨hu, ?_⟩
  have hle : (if rank v = d - 3 then y u v else 0) ≤
             BipartiteBalance.total G.verts (fun w => if rank w = d - 3 then y u w else 0) :=
    single_le_total (G.complete v) (fun w => if rank w = d - 3 then y u w else 0)
  simp only [hv, ite_true] at hle
  omega

end BipartiteSquare


-- WordGraph
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


namespace BipartiteSquare

/-!
# Symbolic Word-Insertion Graph `J(L)` (`WordGraph.lean`)
Core Lean 4.34.1 formalization.

Encodes `J(L)` symbolically for arbitrary `L ≥ 4` (in particular `L ≥ 2^21`) without
ever expanding `2^(2^21)`. Proves:
- Cleared-denominator duration equivalence (`durNum a * 2^(a.cls) = 2^(L-1)`).
- Exact alphabet count `m = 2^L - 1`, exact complementary pair count `M = L * 2^(L-1)`,
  and per-word complementary pair cap `≤ B = 2^(L-1)`.
- Symbolic `Nodup` enumeration of all valid words and size bound `(1)`:
  `6 * D * m^(m+1) < 2^h`.
- Selection Lemma: from any `a ≥ 1` distinct letters, at least `⌈a/4⌉` form a valid word.
- `JGraph L hL`: finite, simple, connected, bipartite, ±1-ranked, degree-2 rank-8 vertices
  `[8, a]`, increasing-path letter persistence, and increasing word-insertion paths.
-/

/-! ## 1. Symbolic Parameters and Elementary Estimates -/

def mParam (L : Nat) : Nat := 2 ^ L - 1
def hParam (L : Nat) : Nat := 4 * (mParam L) ^ 2
def DParam (L : Nat) : Nat := (mParam L + 3) * hParam L
def FParam (L : Nat) : Nat := 2 ^ DParam L
def BParam (L : Nat) : Nat := 2 ^ (L - 1)
def UParam : Nat := 65536 -- = 2^16

theorem two_pow_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ]; omega

theorem mParam_ge_eight {L : Nat} (hL : 4 ≤ L) : 8 ≤ mParam L := by
  unfold mParam
  have h1 : 2 ^ 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have h2 : 2 ^ 4 = 16 := rfl
  omega

theorem mParam_pos {L : Nat} (hL : 1 ≤ L) : 1 ≤ mParam L := by
  unfold mParam
  have h1 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have h2 : 2 ^ 1 = 2 := rfl
  omega

theorem hParam_ge {L : Nat} (hL : 4 ≤ L) : 256 ≤ hParam L := by
  have hm := mParam_ge_eight hL
  unfold hParam
  have hsq : 8 * 8 ≤ mParam L * mParam L := Nat.mul_le_mul hm hm
  simp only [Nat.pow_two]
  omega

theorem DParam_ge {L : Nat} (hL : 4 ≤ L) : 11 * hParam L ≤ DParam L := by
  have hm := mParam_ge_eight hL
  unfold DParam
  exact Nat.mul_le_mul_right (hParam L) (by omega)

/-- Elementary exponent bound `n ≤ 2^n` and `n < 2^n`. -/
theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp := two_pow_pos k
    omega

/-- Geometric sum `∑_{i=1}^k m^i ≤ m^(k+1)` for `m ≥ 2`. -/
theorem geom_pow_sum_le (m : Nat) (hm : 2 ≤ m) :
    ∀ k, (List.range k).foldl (fun acc i => acc + m ^ (i + 1)) 0 ≤ m ^ (k + 1) := by
  intro k
  have haux : ∀ n, (List.range n).foldl (fun acc i => acc + m ^ (i + 1)) 0 + m ^ (n + 1) ≤ 2 * m ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp; omega
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hr : (List.range r).foldl (fun acc i => acc + m ^ (i + 1)) 0 ≤ m ^ (r + 1) := by omega
      have hpow : 2 * m ^ (r + 1) ≤ m ^ (r + 1 + 1) := by
        rw [Nat.pow_succ m (r + 1), Nat.mul_comm (m ^ (r + 1)) m]
        exact Nat.mul_le_mul_right _ hm
      omega
  have := haux k
  omega

/-- Key size bound `(1)`: `6 * D * m^(m+1) < 2^h` for all `m ≥ 8`. -/
theorem size_bound_one_of_m {m : Nat} (hm : 8 ≤ m) :
    6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1) < 2 ^ (4 * m ^ 2) := by
  have hm_lt : m < 2 ^ m := lt_two_pow m
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt hm_lt
  have h1 : 6 * ((m + 3) * (4 * m ^ 2)) ≤ 48 * m ^ 3 := by
    have hle : m + 3 ≤ 2 * m := by omega
    have hmul : (m + 3) * m ^ 2 ≤ (2 * m) * m ^ 2 := Nat.mul_le_mul_right _ hle
    have hpow3 : m ^ 3 = m * m ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlhs : 6 * ((m + 3) * (4 * m ^ 2)) = 24 * ((m + 3) * m ^ 2) := by
      calc 6 * ((m + 3) * (4 * m ^ 2))
          = 6 * (4 * ((m + 3) * m ^ 2)) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (m + 3) 4, Nat.mul_assoc]
        _ = 24 * ((m + 3) * m ^ 2) := by rw [← Nat.mul_assoc]
    have hrhs : 48 * m ^ 3 = 24 * ((2 * m) * m ^ 2) := by
      rw [hpow3]
      calc 48 * (m * m ^ 2) = (24 * 2) * (m * m ^ 2) := rfl
        _ = 24 * (2 * (m * m ^ 2)) := Nat.mul_assoc 24 2 (m * m ^ 2)
        _ = 24 * ((2 * m) * m ^ 2) := by rw [Nat.mul_assoc 2 m (m ^ 2)]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left 24 hmul
  have h2 : 48 * m ^ 3 < 2 ^ (6 + 3 * m) := by
    have hm3 : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left hm_le 3
    have hpow : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h64 : 2 ^ (6 + 3 * m) = 64 * 2 ^ (3 * m) := by
      rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (3 * m) := two_pow_pos (3 * m)
    rw [h64]
    rw [hpow] at hm3
    omega
  have h3 : m ^ (m + 1) ≤ 2 ^ (m * (m + 1)) := by
    calc m ^ (m + 1) ≤ (2 ^ m) ^ (m + 1) := Nat.pow_le_pow_left hm_le (m + 1)
      _ = 2 ^ (m * (m + 1)) := (Nat.pow_mul 2 m (m + 1)).symm
  have hprod : 6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1) < 2 ^ (6 + 3 * m + m * (m + 1)) := by
    have hpos : 0 < 2 ^ (m * (m + 1)) := two_pow_pos _
    have hlt1 : 6 * ((m + 3) * (4 * m ^ 2)) < 2 ^ (6 + 3 * m) := Nat.lt_of_le_of_lt h1 h2
    calc 6 * ((m + 3) * (4 * m ^ 2)) * m ^ (m + 1)
        ≤ 6 * ((m + 3) * (4 * m ^ 2)) * 2 ^ (m * (m + 1)) := Nat.mul_le_mul_left _ h3
      _ < 2 ^ (6 + 3 * m) * 2 ^ (m * (m + 1)) := Nat.mul_lt_mul_of_pos_right hlt1 hpos
      _ = 2 ^ (6 + 3 * m + m * (m + 1)) := (Nat.pow_add 2 _ _).symm
  have hexp : 6 + 3 * m + m * (m + 1) ≤ 4 * m ^ 2 := by
    have hsq : m ^ 2 = m * m := Nat.pow_two m
    have hmul : m * (m + 1) = m * m + m := Nat.mul_succ m m
    have h8m : 8 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  exact Nat.lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hexp)

theorem size_bound_one {L : Nat} (hL : 4 ≤ L) :
    6 * DParam L * (mParam L) ^ (mParam L + 1) < 2 ^ hParam L := by
  unfold DParam hParam
  exact size_bound_one_of_m (mParam_ge_eight hL)

/-! ## 2. Self-Contained `Fin` List Helper and Alphabet `Letter L` -/

/-- Explicit duplicate-free enumeration of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ k ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : x.val < k
    · left
      refine ⟨⟨x.val, h⟩, ih ⟨x.val, h⟩, ?_⟩
      apply Fin.ext; rfl
    · right
      apply Fin.ext
      simp only [Fin.val_last]
      omega

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ k ih =>
    simp only [finList]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact nodup_map_inj (fun a b hab => Fin.ext (by
        have := congrArg Fin.val hab; exact this)) ih
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      rw [List.mem_singleton] at hy
      rcases hx with ⟨a, _, rfl⟩
      have hval := congrArg Fin.val hy
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega

/-- A letter in class `cls : Fin L` with index `idx : Fin (2 ^ cls.val)`. -/
structure Letter (L : Nat) where
  cls : Fin L
  idx : Fin (2 ^ cls.val)
  deriving DecidableEq

/-- Cleared-denominator duration: `durNum a = 2^(L - 1 - cls(a))`, representing `2^(-cls(a))`. -/
def durNum {L : Nat} (a : Letter L) : Nat :=
  2 ^ (L - 1 - a.cls.val)

theorem durNum_pos {L : Nat} (a : Letter L) : 1 ≤ durNum a :=
  two_pow_pos _

/-- Exact cleared-denominator equivalence: `durNum a * 2^(a.cls) = 2^(L - 1)`. -/
theorem durNum_mul_pow {L : Nat} (a : Letter L) :
    durNum a * 2 ^ a.cls.val = BParam L := by
  unfold durNum BParam
  rw [← Nat.pow_add]
  have h : L - 1 - a.cls.val + a.cls.val = L - 1 := by
    have := a.cls.isLt; omega
  rw [h]

/-- Enumeration of all letters in `Letter L`. -/
def allLetters (L : Nat) : List (Letter L) :=
  (finList L).flatMap (fun c => (finList (2 ^ c.val)).map (fun i => Letter.mk c i))

theorem mem_allLetters {L : Nat} (a : Letter L) : a ∈ allLetters L := by
  unfold allLetters
  rw [List.mem_flatMap]
  refine ⟨a.cls, mem_finList a.cls, ?_⟩
  rw [List.mem_map]
  exact ⟨a.idx, mem_finList a.idx, rfl⟩

theorem allLetters_nodup (L : Nat) : (allLetters L).Nodup := by
  unfold allLetters
  have aux : ∀ (cs : List (Fin L)), cs.Nodup →
      (cs.flatMap (fun c => (finList (2 ^ c.val)).map (fun i => Letter.mk c i))).Nodup := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c t ih =>
      rw [List.nodup_cons] at hcs
      rcases hcs with ⟨hc, ht⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih ht, ?_⟩
      · exact nodup_map_inj (fun x y hxy => by
          cases hxy; rfl) (finList_nodup (2 ^ c.val))
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_map] at hx
        rw [List.mem_flatMap] at hy
        rcases hx with ⟨i₁, _, rfl⟩
        rcases hy with ⟨c₂, hc₂, hmem⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨i₂, _, hmk⟩
        have hceq : c₂ = c := congrArg Letter.cls hmk
        exact hc (hceq ▸ hc₂)
  exact aux (finList L) (finList_nodup L)

theorem sum_two_pow_finList : ∀ n, BipartiteBalance.total (finList n) (fun c => 2 ^ c.val) = 2 ^ n - 1
  | 0 => rfl
  | k + 1 => by
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have h1 : BipartiteBalance.total (finList k) (fun x => 2 ^ (Fin.castSucc x).val) =
              BipartiteBalance.total (finList k) (fun x => 2 ^ x.val) := rfl
    rw [h1, sum_two_pow_finList k]
    simp only [Fin.val_last]
    have hp := two_pow_pos k
    rw [Nat.pow_succ]
    omega

theorem allLetters_length (L : Nat) : (allLetters L).length = mParam L := by
  rw [← total_const_one]
  unfold allLetters
  rw [total_flatMap]
  have hcongr : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i)) (fun _ => 1)) =
      BipartiteBalance.total (finList L) (fun c => 2 ^ c.val) := by
    apply total_congr
    intro c _
    rw [total_const_one, List.length_map, finList_length]
  rw [hcongr, sum_two_pow_finList L]
  rfl

/-- Number of letters with `cls.val ≤ k` is strictly less than `2^(k + 1)`. -/
theorem count_letters_cls_le {L : Nat} (k : Nat) :
    BipartiteBalance.total (allLetters L) (fun a => if a.cls.val ≤ k then 1 else 0) < 2 ^ (k + 1) := by
  unfold allLetters
  rw [total_flatMap]
  have hstep : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i))
        (fun a => if a.cls.val ≤ k then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun c => if c.val ≤ k then 2 ^ c.val else 0) := by
    apply total_congr
    intro c _
    rw [total_map]
    by_cases hc : c.val ≤ k
    · simp only [hc, ite_true]
      rw [total_const_one, finList_length]
    · simp only [hc, ite_false]
      exact total_zero _
  rw [hstep]
  -- Prove for all n, total (finList n) (fun c => if c.val ≤ k then 2^c.val else 0) < 2^(k+1)
  have aux : ∀ n, BipartiteBalance.total (finList n) (fun c => if c.val ≤ k then 2 ^ c.val else 0) ≤ 2 ^ (min n (k + 1)) - 1 := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ r ih =>
      simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
      have h1 : BipartiteBalance.total (finList r) (fun x => if (Fin.castSucc x).val ≤ k then 2 ^ (Fin.castSucc x).val else 0) =
                BipartiteBalance.total (finList r) (fun x => if x.val ≤ k then 2 ^ x.val else 0) := rfl
      rw [h1]
      simp only [Fin.val_last]
      by_cases hr : r ≤ k
      · simp only [hr, ite_true]
        have hmin1 : min r (k + 1) = r := by omega
        have hmin2 : min (r + 1) (k + 1) = r + 1 := by omega
        rw [hmin1] at ih
        rw [hmin2, Nat.pow_succ]
        have hp := two_pow_pos r
        omega
      · simp only [hr, ite_false, Nat.add_zero]
        have hmin1 : min r (k + 1) = k + 1 := by omega
        have hmin2 : min (r + 1) (k + 1) = k + 1 := by omega
        rw [hmin1] at ih
        rw [hmin2]
        exact ih
  have hle := aux L
  have hpow : 2 ^ (min L (k + 1)) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp := two_pow_pos (min L (k + 1))
  omega

/-! ## 3. Complementary Pairs and Per-Word Incidence Bound -/

/-- Two letters are complementary iff their class indices sum to `L - 1`. -/
def Comp (L : Nat) (a b : Letter L) : Prop :=
  a.cls.val + b.cls.val = L - 1

instance (L : Nat) (a b : Letter L) : Decidable (Comp L a b) :=
  inferInstanceAs (Decidable (a.cls.val + b.cls.val = L - 1))

theorem Comp.symm {L : Nat} {a b : Letter L} (h : Comp L a b) : Comp L b a := by
  unfold Comp at *; omega

/-- Every letter `a` has exactly `durNum a = 2^(L - 1 - a.cls)` complementary partners. -/
theorem comp_partners_count {L : Nat} (a : Letter L) :
    BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0) = durNum a := by
  unfold allLetters
  rw [total_flatMap]
  let target : Fin L := ⟨L - 1 - a.cls.val, by have := a.cls.isLt; omega⟩
  have hcongr : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i))
        (fun b => if Comp L a b then 1 else 0)) =
      BipartiteBalance.total (finList L) (fun c => if c = target then durNum a else 0) := by
    apply total_congr
    intro c _
    rw [total_map]
    by_cases hct : c = target
    · subst hct
      simp only [ite_true]
      have hall : BipartiteBalance.total (finList (2 ^ target.val))
          (fun i => if Comp L a (Letter.mk target i) then 1 else 0) =
          BipartiteBalance.total (finList (2 ^ target.val)) (fun _ => 1) := by
        apply total_congr
        intro i _
        have hc : Comp L a (Letter.mk target i) := by
          unfold Comp; simp only [target]; have := a.cls.isLt; omega
        simp only [hc, ite_true]
      rw [hall, total_const_one, finList_length]
      rfl
    · simp only [hct, ite_false]
      apply total_eq_zero_of_all_zero
      intro i _
      have hnc : ¬ Comp L a (Letter.mk c i) := by
        intro hc
        apply hct
        apply Fin.ext
        unfold Comp at hc
        dsimp only at hc
        change c.val = L - 1 - a.cls.val
        have := a.cls.isLt
        omega
      simp only [hnc, ite_false]
  rw [hcongr]
  exact total_ite_eq (finList_nodup L) (mem_finList target) (durNum a)

/-- Total number of ordered complementary pairs `(a, b)` is `L * B = L * 2^(L - 1)`. -/
theorem total_comp_pairs (L : Nat) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) =
    L * BParam L := by
  have h1 : BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) =
      BipartiteBalance.total (allLetters L) durNum :=
    total_congr _ _ _ (fun a _ => comp_partners_count a)
  rw [h1]
  unfold allLetters
  rw [total_flatMap]
  have h2 : BipartiteBalance.total (finList L)
      (fun c => BipartiteBalance.total ((finList (2 ^ c.val)).map (fun i => Letter.mk c i)) durNum) =
      BipartiteBalance.total (finList L) (fun _ => BParam L) := by
    apply total_congr
    intro c _
    rw [total_map]
    have hconst : BipartiteBalance.total (finList (2 ^ c.val)) (fun i => durNum (Letter.mk c i)) =
        BipartiteBalance.total (finList (2 ^ c.val)) (fun _ => 1 * 2 ^ (L - 1 - c.val)) := by
      apply total_congr
      intro i _; simp [durNum]
    rw [hconst, total_scale_right, total_const_one, finList_length]
    have heq := durNum_mul_pow (Letter.mk c ⟨0, two_pow_pos c.val⟩)
    unfold durNum at heq
    rw [Nat.mul_comm] at heq
    exact heq
  rw [h2]
  have hconst2 : BipartiteBalance.total (finList L) (fun _ => BParam L) =
      BipartiteBalance.total (finList L) (fun _ => 1 * BParam L) := by
    apply total_congr; intro _ _; simp
  rw [hconst2, total_scale_right, total_const_one, finList_length]

/-! ## 4. Valid Words, Per-Word Incidence Cap, Symbolic Enumeration, and Selection Lemma -/

def wordDurNum {L : Nat} (xs : List (Letter L)) : Nat :=
  BipartiteBalance.total xs durNum

/-- A valid word: nonempty, duplicate-free list of letters with total duration `≤ 1` (`wordDurNum ≤ B`). -/
structure Word (L : Nat) where
  letters : List (Letter L)
  ne_nil : letters ≠ []
  nodup : letters.Nodup
  dur_le : wordDurNum letters ≤ BParam L

instance (L : Nat) : DecidableEq (Word L) := fun w₁ w₂ =>
  if h : w₁.letters = w₂.letters then
    isTrue (by cases w₁; cases w₂; cases h; rfl)
  else
    isFalse (fun heq => h (congrArg Word.letters heq))

theorem Word.ext {L : Nat} {w₁ w₂ : Word L} (h : w₁.letters = w₂.letters) : w₁ = w₂ := by
  cases w₁; cases w₂; cases h; rfl

theorem Word.length_le_B {L : Nat} (w : Word L) : w.letters.length ≤ BParam L := by
  have h1 : w.letters.length ≤ wordDurNum w.letters := by
    rw [← total_const_one]
    exact total_le_total w.letters (fun _ => 1) durNum (fun a _ => durNum_pos a)
  exact Nat.le_trans h1 w.dur_le

theorem two_pow_pred_double {L : Nat} (hL : 1 ≤ L) : 2 ^ L = 2 * 2 ^ (L - 1) := by
  cases L with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem Word.length_le_m {L : Nat} (hL : 1 ≤ L) (w : Word L) : w.letters.length ≤ mParam L := by
  have hB := w.length_le_B
  unfold BParam mParam at *
  have h2 := two_pow_pred_double hL
  have hp := two_pow_pos (L - 1)
  omega

/-- Per-word complementary-pair bound: any fixed word `w` covers at most `B` complementary pairs
    in the first coordinate (and by symmetry in the second coordinate). -/
theorem word_comp_first_le {L : Nat} (w : Word L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) ≤
    BParam L := by
  have h1 : BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allLetters L) (fun a => if a ∈ w.letters then durNum a else 0) := by
    apply total_congr
    intro a _
    by_cases ha : a ∈ w.letters
    · simp only [ha, and_true, ite_true]
      exact comp_partners_count a
    · simp only [ha, and_false, ite_false]
      exact total_zero _
  rw [h1]
  -- Sum over `a ∈ allLetters L` with `a ∈ w.letters` equals `wordDurNum w.letters`
  have hsum_subset : ∀ (xs ys : List (Letter L)), xs.Nodup → ys.Nodup → (∀ a ∈ ys, a ∈ xs) →
      BipartiteBalance.total xs (fun a => if a ∈ ys then durNum a else 0) = BipartiteBalance.total ys durNum := by
    intro xs ys hxs hys hsub
    induction ys generalizing xs with
    | nil =>
      apply total_eq_zero_of_all_zero
      intro a _; simp
    | cons y t ih =>
      rw [List.nodup_cons] at hys
      rcases hys with ⟨hy_not, ht_nodup⟩
      have hsplit : BipartiteBalance.total xs (fun a => if a ∈ y :: t then durNum a else 0) =
          BipartiteBalance.total xs (fun a => if a = y then durNum y else 0) +
          BipartiteBalance.total xs (fun a => if a ∈ t then durNum a else 0) := by
        rw [← total_add_fn]
        apply total_congr
        intro a _
        by_cases hay : a = y
        · subst hay
          simp only [List.mem_cons, true_or, ite_true, hy_not, ite_false, Nat.add_zero]
        · simp only [List.mem_cons, hay, false_or, ite_false, Nat.zero_add]
      rw [hsplit, total_ite_eq hxs (hsub y (List.Mem.head t)) (durNum y),
          ih xs hxs ht_nodup (fun a ha => hsub a (List.Mem.tail y ha)), total_cons]
  rw [hsum_subset (allLetters L) w.letters (allLetters_nodup L) w.nodup (fun a _ => mem_allLetters a)]
  exact w.dur_le

theorem word_comp_second_le {L : Nat} (w : Word L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) ≤
    BParam L := by
  rw [BipartiteBalance.exchange]
  have hcongr : BipartiteBalance.total (allLetters L) (fun b =>
      BipartiteBalance.total (allLetters L) (fun a => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) =
      BipartiteBalance.total (allLetters L) (fun b =>
      BipartiteBalance.total (allLetters L) (fun a => if Comp L b a ∧ b ∈ w.letters then 1 else 0)) := by
    apply total_congr
    intro b _
    apply total_congr
    intro a _
    by_cases h : Comp L a b
    · have h' := h.symm; simp [h, h']
    · have h' : ¬ Comp L b a := fun hc => h hc.symm
      simp [h, h']
  rw [hcongr]
  exact word_comp_first_le w

/-- All lists of exact length `k` drawn from `A`. -/
def listsOfLen {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap (fun a => (listsOfLen A k).map (fun xs => a :: xs))

theorem listsOfLen_length {α : Type} (A : List α) (k : Nat) :
    (listsOfLen A k).length = A.length ^ k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [listsOfLen]
    rw [← total_const_one, total_flatMap]
    have hc : BipartiteBalance.total A (fun a => BipartiteBalance.total ((listsOfLen A r).map (fun xs => a :: xs)) (fun _ => 1)) =
        BipartiteBalance.total A (fun _ => 1 * (A.length ^ r)) := by
      apply total_congr
      intro a _
      rw [total_const_one, List.length_map, ih, Nat.one_mul]
    rw [hc, total_scale_right, total_const_one, Nat.pow_succ, Nat.mul_comm]

theorem listsOfLen_nodup {α : Type} {A : List α} (hA : A.Nodup) (k : Nat) :
    (listsOfLen A k).Nodup := by
  induction k with
  | zero => simp [listsOfLen]
  | succ r ih =>
    simp only [listsOfLen]
    have aux : ∀ (l : List α), l.Nodup →
        (l.flatMap (fun a => (listsOfLen A r).map (fun xs => a :: xs))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.nodup_cons] at hl
        rcases hl with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht ht, ?_⟩
        · exact nodup_map_inj (fun x y hxy => (List.cons.inj hxy).2) ih
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨xs, _, rfl⟩
          rcases hy with ⟨b, hb, hmem⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨ys, _, hcons⟩
          have hba : b = a := (List.cons.inj hcons).1
          exact ha (hba ▸ hb)
    exact aux A hA

theorem mem_listsOfLen {α : Type} {A : List α} {xs : List α}
    (hmem : ∀ x ∈ xs, x ∈ A) : xs ∈ listsOfLen A xs.length := by
  induction xs with
  | nil => simp [listsOfLen]
  | cons a t ih =>
    simp only [List.length_cons, listsOfLen, List.mem_flatMap, List.mem_map]
    exact ⟨a, hmem a (List.Mem.head t), t, ih (fun x hx => hmem x (List.Mem.tail a hx)), rfl⟩

theorem length_of_mem_listsOfLen {α : Type} {A : List α} {k : Nat} {xs : List α}
    (h : xs ∈ listsOfLen A k) : xs.length = k := by
  induction k generalizing xs with
  | zero =>
    simp only [listsOfLen, List.mem_singleton] at h
    subst h; rfl
  | succ r ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨a, _, ys, hys, rfl⟩
    simp [ih hys]

/-- Convert a list of candidate letter-lists into valid `Word L` values. -/
def toWords {L : Nat} : List (List (Letter L)) → List (Word L)
  | [] => []
  | xs :: rest =>
    if h1 : xs ≠ [] then
      if h2 : xs.Nodup then
        if h3 : wordDurNum xs ≤ BParam L then
          Word.mk xs h1 h2 h3 :: toWords rest
        else toWords rest
      else toWords rest
    else toWords rest

theorem toWords_length_le {L : Nat} (ls : List (List (Letter L))) :
    (toWords ls).length ≤ ls.length := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons xs rest ih =>
    simp only [toWords, List.length_cons]
    split
    · split
      · split
        · simp only [List.length_cons]; omega
        · omega
      · omega
    · omega

theorem mem_toWords_iff {L : Nat} (ls : List (List (Letter L))) (w : Word L) :
    w ∈ toWords ls ↔ w.letters ∈ ls := by
  induction ls with
  | nil => simp [toWords]
  | cons xs rest ih =>
    simp only [toWords, List.mem_cons]
    split
    · split
      · split
        · simp only [List.mem_cons, ih]
          constructor
          · rintro (rfl | h)
            · left; rfl
            · right; exact h
          · rintro (h | h)
            · left; exact Word.ext h
            · right; exact h
        · rw [ih]
          constructor
          · intro h; right; exact h
          · rintro (h | h)
            · exact absurd (h ▸ w.dur_le) ‹_›
            · exact h
      · rw [ih]
        constructor
        · intro h; right; exact h
        · rintro (h | h)
          · exact absurd (h ▸ w.nodup) ‹_›
          · exact h
    · rw [ih]
      constructor
      · intro h; right; exact h
      · rintro (h | h)
        · exact absurd (h ▸ w.ne_nil) ‹_›
        · exact h

theorem toWords_nodup {L : Nat} {ls : List (List (Letter L))} (h : ls.Nodup) :
    (toWords ls).Nodup := by
  induction ls with
  | nil => simp [toWords]
  | cons xs rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hxs, hrest⟩
    simp only [toWords]
    split
    · split
      · split
        · rw [List.nodup_cons]
          refine ⟨?_, ih hrest⟩
          intro hmem
          rw [mem_toWords_iff] at hmem
          exact hxs hmem
        · exact ih hrest
      · exact ih hrest
    · exact ih hrest

/-- All candidate lists of lengths `1 .. k`. -/
def allListsUpTo {α : Type} (A : List α) : Nat → List (List α)
  | 0 => []
  | k + 1 => allListsUpTo A k ++ listsOfLen A (k + 1)

theorem allListsUpTo_length {α : Type} (A : List α) (k : Nat) :
    (allListsUpTo A k).length = (List.range k).foldl (fun acc i => acc + A.length ^ (i + 1)) 0 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [allListsUpTo, List.length_append, ih, listsOfLen_length,
               List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_le_of_mem_allListsUpTo {α : Type} {A : List α} {k : Nat} {xs : List α}
    (h : xs ∈ allListsUpTo A k) : xs.length ≤ k := by
  induction k with
  | zero => simp [allListsUpTo] at h
  | succ r ih =>
    simp only [allListsUpTo, List.mem_append] at h
    rcases h with h1 | h2
    · have := ih h1; omega
    · have := length_of_mem_listsOfLen h2; omega

theorem allListsUpTo_nodup {α : Type} {A : List α} (hA : A.Nodup) (k : Nat) :
    (allListsUpTo A k).Nodup := by
  induction k with
  | zero => simp [allListsUpTo]
  | succ r ih =>
    simp only [allListsUpTo]
    rw [List.nodup_append]
    refine ⟨ih, listsOfLen_nodup hA (r + 1), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := length_le_of_mem_allListsUpTo hx
    have h2 := length_of_mem_listsOfLen hy
    omega

theorem mem_allListsUpTo {α : Type} {A : List α} {k : Nat} {xs : List α}
    (hne : xs ≠ []) (hlen : xs.length ≤ k) (hmem : ∀ x ∈ xs, x ∈ A) :
    xs ∈ allListsUpTo A k := by
  induction k with
  | zero =>
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ r ih =>
    simp only [allListsUpTo, List.mem_append]
    by_cases heq : xs.length = r + 1
    · right
      rw [← heq]
      exact mem_listsOfLen hmem
    · left
      exact ih (by omega)

/-- Symbolic `Nodup` enumeration of all valid words in `Word L`. -/
def allWords (L : Nat) : List (Word L) :=
  toWords (allListsUpTo (allLetters L) (mParam L))

theorem allWords_nodup (L : Nat) : (allWords L).Nodup :=
  toWords_nodup (allListsUpTo_nodup (allLetters_nodup L) (mParam L))

theorem mem_allWords {L : Nat} (hL : 1 ≤ L) (w : Word L) : w ∈ allWords L := by
  unfold allWords
  rw [mem_toWords_iff]
  exact mem_allListsUpTo w.ne_nil (w.length_le_m hL) (fun a _ => mem_allLetters a)

/-- Word cardinality upper bound: `|allWords L| ≤ m^(m + 1)`. -/
theorem allWords_length_le {L : Nat} (hL : 4 ≤ L) :
    (allWords L).length ≤ (mParam L) ^ (mParam L + 1) := by
  unfold allWords
  have h1 := toWords_length_le (allListsUpTo (allLetters L) (mParam L))
  rw [allListsUpTo_length, allLetters_length] at h1
  have hm := mParam_ge_eight hL
  exact Nat.le_trans h1 (geom_pow_sum_le (mParam L) (by omega) (mParam L))

/-! ## 5. Duration Selection Lemma -/

/-- Simple insertion sort of letters by ascending `cls.val` (decreasing duration). -/
def insertByCls {L : Nat} (a : Letter L) : List (Letter L) → List (Letter L)
  | [] => [a]
  | b :: rest => if a.cls.val ≤ b.cls.val then a :: b :: rest else b :: insertByCls a rest

def sortByCls {L : Nat} : List (Letter L) → List (Letter L)
  | [] => []
  | a :: rest => insertByCls a (sortByCls rest)

def ClsSorted {L : Nat} : List (Letter L) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.cls.val ≤ b.cls.val ∧ ClsSorted (b :: rest)

theorem insertByCls_length {L : Nat} (a : Letter L) (xs : List (Letter L)) :
    (insertByCls a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val <;> simp [h, ih]

theorem mem_insertByCls {L : Nat} (a x : Letter L) (xs : List (Letter L)) :
    x ∈ insertByCls a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByCls]
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp [h]
    · simp only [h, ite_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)
      · rintro (rfl | rfl | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hr)

theorem insertByCls_nodup {L : Nat} {a : Letter L} {xs : List (Letter L)}
    (ha : a ∉ xs) (hxs : xs.Nodup) : (insertByCls a xs).Nodup := by
  induction xs with
  | nil => simp [insertByCls]
  | cons b rest ih =>
    rw [List.nodup_cons] at hxs
    rcases hxs with ⟨hb, hrest⟩
    have ha_ne : a ≠ b := fun h => ha (h ▸ List.Mem.head rest)
    have ha_rest : a ∉ rest := fun h => ha (List.Mem.tail b h)
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp only [h, ite_true, List.nodup_cons]
      exact ⟨ha, hb, hrest⟩
    · simp only [h, ite_false, List.nodup_cons]
      refine ⟨?_, ih ha_rest hrest⟩
      rw [mem_insertByCls]
      rintro (rfl | hmem)
      · exact ha_ne rfl
      · exact hb hmem

theorem insertByCls_sorted {L : Nat} (a : Letter L) {xs : List (Letter L)}
    (hs : ClsSorted xs) : ClsSorted (insertByCls a xs) := by
  induction xs with
  | nil => trivial
  | cons b rest ih =>
    simp only [insertByCls]
    by_cases h : a.cls.val ≤ b.cls.val
    · simp only [h, ite_true]
      exact ⟨h, hs⟩
    · simp only [h, ite_false]
      cases rest with
      | nil =>
        simp only [insertByCls]
        exact ⟨by omega, trivial⟩
      | cons c rest' =>
        rcases hs with ⟨hbc, hcr⟩
        have hih := ih hcr
        simp only [insertByCls] at hih ⊢
        by_cases hac : a.cls.val ≤ c.cls.val
        · simp only [hac, ite_true] at hih ⊢
          exact ⟨by omega, hih⟩
        · simp only [hac, ite_false] at hih ⊢
          exact ⟨hbc, hih⟩

theorem sortByCls_length {L : Nat} (xs : List (Letter L)) : (sortByCls xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [sortByCls, insertByCls_length, ih]

theorem mem_sortByCls {L : Nat} (x : Letter L) (xs : List (Letter L)) :
    x ∈ sortByCls xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortByCls]
  | cons a rest ih => simp [sortByCls, mem_insertByCls, ih]

theorem sortByCls_nodup {L : Nat} {xs : List (Letter L)} (h : xs.Nodup) : (sortByCls xs).Nodup := by
  induction xs with
  | nil => simp [sortByCls]
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, hrest⟩
    exact insertByCls_nodup (by rw [mem_sortByCls]; exact ha) (ih hrest)

theorem sortByCls_sorted {L : Nat} (xs : List (Letter L)) : ClsSorted (sortByCls xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact insertByCls_sorted a ih

/-- In a `ClsSorted` list, every element in the prefix `take (p+1)` has `cls ≤` the element at `p`. -/
theorem clsSorted_le_of_take {L : Nat} {xs : List (Letter L)} (hs : ClsSorted xs) :
    ∀ {a : Letter L} {pre suf : List (Letter L)}, xs = pre ++ a :: suf →
      ∀ x ∈ pre, x.cls.val ≤ a.cls.val := by
  induction xs with
  | nil =>
    intro a pre suf heq
    cases pre <;> cases heq
  | cons h t ih =>
    intro a pre suf heq x hx
    cases pre with
    | nil => cases hx
    | cons p pre' =>
      have hp : h = p := (List.cons.inj heq).1
      have ht : t = pre' ++ a :: suf := (List.cons.inj heq).2
      subst hp
      cases t with
      | nil => cases pre' <;> cases ht
      | cons b t' =>
        rcases hs with ⟨hpb, hbt⟩
        cases pre' with
        | nil =>
          have hba : b = a := (List.cons.inj ht).1
          subst hba
          cases hx with
          | head => exact hpb
          | tail _ hm => cases hm
        | cons q pre'' =>
          have hba : b.cls.val ≤ a.cls.val := ih hbt ht b (by
            have hbq : b = q := (List.cons.inj ht).1
            rw [hbq]; exact List.Mem.head _)
          cases hx with
          | head => exact Nat.le_trans hpb hba
          | tail _ hm => exact ih hbt ht x hm

theorem nodup_filter_list {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ite_false]
      exact ih ht
    · simp only [ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih ht⟩

/-- If a `Nodup` list `zs` satisfies `∀ x ∈ zs, x.cls.val ≤ k`, then `zs.length < 2^(k + 1)`. -/
theorem nodup_cls_le_length_lt {L : Nat} {zs : List (Letter L)} (hnodup : zs.Nodup) {k : Nat}
    (hcls : ∀ x ∈ zs, x.cls.val ≤ k) : zs.length < 2 ^ (k + 1) := by
  have h1 : zs.length ≤ BipartiteBalance.total (allLetters L) (fun a => if a.cls.val ≤ k then 1 else 0) := by
    have haux : ∀ (xs ys : List (Letter L)), xs.Nodup → ys.Nodup → (∀ y ∈ ys, y ∈ xs) →
        (∀ y ∈ ys, y.cls.val ≤ k) →
        ys.length ≤ BipartiteBalance.total xs (fun a => if a.cls.val ≤ k then 1 else 0) := by
      intro xs ys hxs hys hsub hck
      induction ys generalizing xs with
      | nil => exact Nat.zero_le _
      | cons y t ih =>
        rw [List.nodup_cons] at hys
        rcases hys with ⟨hy_not, ht_nodup⟩
        have hsplit : BipartiteBalance.total xs (fun a => if a.cls.val ≤ k then 1 else 0) ≥
            BipartiteBalance.total xs (fun a => if a = y then 1 else 0) +
            BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
          rw [← total_add_fn]
          apply total_le_total
          intro a _
          by_cases hay : a = y
          · subst hay
            have hyk := hck a (List.Mem.head t)
            simp [hyk]
          · by_cases hak : a.cls.val ≤ k <;> simp [hay, hak]
        have hrec : t.length ≤ BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
          have hle_t : t.length ≤ BipartiteBalance.total (xs.filter (fun a => decide (a ≠ y)))
              (fun a => if a.cls.val ≤ k then 1 else 0) := by
            have hfnodup : (xs.filter (fun a => decide (a ≠ y))).Nodup :=
              nodup_filter_list _ hxs
            have hfsub : ∀ z ∈ t, z ∈ xs.filter (fun a => decide (a ≠ y)) := by
              intro z hz
              rw [List.mem_filter]
              exact ⟨hsub z (List.Mem.tail y hz), decide_eq_true (fun hzy => hy_not (hzy ▸ hz))⟩
            exact ih (xs.filter (fun a => decide (a ≠ y))) hfnodup ht_nodup hfsub
              (fun z hz => hck z (List.Mem.tail y hz))
          have hfilt : BipartiteBalance.total (xs.filter (fun a => decide (a ≠ y)))
              (fun a => if a.cls.val ≤ k then 1 else 0) =
              BipartiteBalance.total xs (fun a => if a ≠ y ∧ a.cls.val ≤ k then 1 else 0) := by
            clear hle_t hsplit ih hxs hsub
            induction xs with
            | nil => rfl
            | cons x xr ihx =>
              rw [List.filter_cons, total_cons]
              by_cases hxy : x ≠ y
              · have hd : decide (x ≠ y) = true := decide_eq_true hxy
                rw [hd]
                simp only [ite_true, total_cons, ihx]
                by_cases hxk : x.cls.val ≤ k <;> simp [hxy, hxk]
              · have hd : decide (x ≠ y) = false := decide_eq_false hxy
                rw [hd]
                simp only [Bool.false_eq_true, ite_false, ihx]
                have hf : ¬ (x ≠ y ∧ x.cls.val ≤ k) := fun h => hxy h.1
                simp only [hf, ite_false, Nat.zero_add]
          rw [← hfilt]
          exact hle_t
        have hy1 : BipartiteBalance.total xs (fun a => if a = y then 1 else 0) = 1 :=
          total_ite_eq hxs (hsub y (List.Mem.head t)) 1
        rw [List.length_cons]
        omega
    exact haux (allLetters L) zs (allLetters_nodup L) hnodup (fun a _ => mem_allLetters a) hcls
  exact Nat.lt_of_le_of_lt h1 (count_letters_cls_le k)

/-- Duration Selection Lemma: from any nonempty duplicate-free list `A` of letters,
    there exists a valid word `w` using only letters from `A` with `A.length ≤ 4 * w.letters.length`. -/
theorem selection_lemma {L : Nat} (A : List (Letter L)) (hne : A ≠ []) (hnodup : A.Nodup) :
    ∃ w : Word L, (∀ a ∈ w.letters, a ∈ A) ∧ A.length ≤ 4 * w.letters.length := by
  let S := sortByCls A
  have hS_len : S.length = A.length := sortByCls_length A
  have hS_nodup : S.Nodup := sortByCls_nodup hnodup
  have hS_sorted : ClsSorted S := sortByCls_sorted A
  have hS_mem : ∀ a ∈ S, a ∈ A := fun a ha => (mem_sortByCls a A).mp ha
  by_cases hsmall : A.length ≤ 4
  · cases hS : S with
    | nil =>
      have : A.length = 0 := by rw [← hS_len, hS]; rfl
      cases A with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at this
    | cons a rest =>
      have hdur : wordDurNum [a] ≤ BParam L := by
        simp only [wordDurNum, total_cons, total_nil, Nat.add_zero, durNum, BParam]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨Word.mk [a] (by simp) (by simp) hdur, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact hS_mem x (hS ▸ List.Mem.head rest)
      · simp only [List.length_singleton]; omega
  · -- A.length ≥ 5: take the suffix of length k = (A.length + 3) / 4 (i.e. drop r = A.length - k)
    let k := (A.length + 3) / 4
    let r := A.length - k
    let W := S.drop r
    have hk_pos : 1 ≤ k := by omega
    have hr_le : r ≤ S.length := by omega
    have hW_len : W.length = k := by
      simp only [W, List.length_drop, hS_len]; omega
    have hW_ne : W ≠ [] := by
      intro h; have : W.length = 0 := by rw [h]; rfl
      omega
    have htake_drop : S.take r ++ W = S := List.take_append_drop r S
    have hW_nodup : W.Nodup := by
      have hn := hS_nodup
      rw [← htake_drop, List.nodup_append] at hn
      exact hn.2.1
    -- For every element `a ∈ W`, at least `r + 1` distinct letters in `S` have `cls ≤ a.cls`,
    -- so `r + 1 < 2^(a.cls + 1)`, hence `(r + 1) * durNum a ≤ 2 * BParam L`.
    have hbound_each : ∀ a ∈ W, (r + 1) * durNum a ≤ 2 * BParam L := by
      intro a ha
      rcases List.append_of_mem ha with ⟨w1, w2, hW_eq⟩
      have hS_eq : S = (S.take r ++ w1) ++ a :: w2 := by
        calc S = S.take r ++ W := htake_drop.symm
          _ = S.take r ++ (w1 ++ a :: w2) := by rw [hW_eq]
          _ = (S.take r ++ w1) ++ a :: w2 := (List.append_assoc _ _ _).symm
      let pref := (S.take r ++ w1) ++ [a]
      have hpref_nodup : pref.Nodup := by
        have hS_eq2 : S = pref ++ w2 := by
          calc S = (S.take r ++ w1) ++ (a :: w2) := hS_eq
            _ = (S.take r ++ w1) ++ ([a] ++ w2) := rfl
            _ = ((S.take r ++ w1) ++ [a]) ++ w2 := (List.append_assoc _ _ _).symm
        have hn := hS_nodup
        rw [hS_eq2, List.nodup_append] at hn
        exact hn.1
      have hpref_cls : ∀ x ∈ pref, x.cls.val ≤ a.cls.val := by
        intro x hx
        have hx' : x ∈ S.take r ++ w1 ∨ x = a := by
          simp only [pref, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | h2) | h3
          · exact Or.inl (List.mem_append.mpr (Or.inl h1))
          · exact Or.inl (List.mem_append.mpr (Or.inr h2))
          · exact Or.inr h3
        rcases hx' with hx1 | rfl
        · exact clsSorted_le_of_take hS_sorted hS_eq x hx1
        · exact Nat.le_refl _
      have hlt := nodup_cls_le_length_lt hpref_nodup hpref_cls
      have hpref_len : r + 1 ≤ pref.length := by
        simp only [pref, List.length_append, List.length_take, List.length_singleton]
        omega
      have hr1_lt : r + 1 < 2 ^ (a.cls.val + 1) := Nat.lt_of_le_of_lt hpref_len hlt
      have hr1_le : r + 1 ≤ 2 ^ (a.cls.val + 1) := Nat.le_of_lt hr1_lt
      calc (r + 1) * durNum a
          ≤ 2 ^ (a.cls.val + 1) * durNum a := Nat.mul_le_mul_right _ hr1_le
        _ = 2 * (durNum a * 2 ^ a.cls.val) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ a.cls.val) 2, Nat.mul_assoc,
                Nat.mul_comm (2 ^ a.cls.val) (durNum a)]
        _ = 2 * BParam L := by rw [durNum_mul_pow a]
    -- Sum `(r + 1) * durNum a ≤ 2 * BParam L` over `a ∈ W`
    have hsum_mul : (r + 1) * wordDurNum W ≤ k * (2 * BParam L) := by
      unfold wordDurNum
      rw [← total_scale_left]
      have hle : BipartiteBalance.total W (fun a => (r + 1) * durNum a) ≤
                 BipartiteBalance.total W (fun _ => 1 * (2 * BParam L)) := by
        apply total_le_total
        intro a ha
        rw [Nat.one_mul]
        exact hbound_each a ha
      rw [total_scale_right, total_const_one, hW_len] at hle
      exact hle
    -- Since A.length ≥ 5, `2 * k ≤ r + 1` (i.e. `3 * k ≤ A.length + 1`)!
    have h2k_le : 2 * k ≤ r + 1 := by omega
    have hmul_le : (r + 1) * wordDurNum W ≤ (r + 1) * BParam L := by
      calc (r + 1) * wordDurNum W
          ≤ k * (2 * BParam L) := hsum_mul
        _ = (2 * k) * BParam L := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
        _ ≤ (r + 1) * BParam L := Nat.mul_le_mul_right _ h2k_le
    have hdur : wordDurNum W ≤ BParam L := Nat.le_of_mul_le_mul_left hmul_le (by omega)
    refine ⟨Word.mk W hW_ne hW_nodup hdur, ?_, ?_⟩
    · intro a ha
      apply hS_mem
      rw [← htake_drop, List.mem_append]
      right; exact ha
    · simp only [hW_len]; omega

/-! ## 6. The Word-Insertion Graph `J(L)` -/

/-- Vertices of `J(L)`: spine vertices `p_0 .. p_D` and word vertices `[j, w]` for `7 ≤ j ≤ D - 1`. -/
inductive JVert (L : Nat) where
  | spine (j : Nat) (hj : j ≤ DParam L)
  | word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (w : Word L)
      (hlen : w.letters.length ≤ max 1 (j / hParam L))

instance (L : Nat) : DecidableEq (JVert L) := fun u v =>
  match u, v with
  | .spine j₁ _, .spine j₂ _ =>
    if h : j₁ = j₂ then isTrue (by subst h; rfl)
    else isFalse (fun heq => h (by cases heq; rfl))
  | .word j₁ _ _ w₁ _, .word j₂ _ _ w₂ _ =>
    if h : j₁ = j₂ ∧ w₁ = w₂ then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))
  | .spine _ _, .word _ _ _ _ _ => isFalse (fun h => by cases h)
  | .word _ _ _ _ _, .spine _ _ => isFalse (fun h => by cases h)

def JVert.rank {L : Nat} : JVert L → Nat
  | .spine j _ => j
  | .word j _ _ _ _ => j

/-- Single-letter insertion `w1 ↦ w2`. -/
def IsInsert {α : Type} (xs ys : List α) : Prop :=
  ∃ pre post a, xs = pre ++ post ∧ ys = pre ++ a :: post

theorem IsInsert.mem_subset {α : Type} {xs ys : List α} (h : IsInsert xs ys) :
    ∀ x ∈ xs, x ∈ ys := by
  rcases h with ⟨pre, post, a, rfl, rfl⟩
  intro x hx
  rw [List.mem_append] at hx ⊢
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.Mem.tail a h2)

theorem IsInsert.length_eq {α : Type} {xs ys : List α} (h : IsInsert xs ys) :
    ys.length = xs.length + 1 := by
  rcases h with ⟨pre, post, a, rfl, rfl⟩
  simp [List.length_append]
  omega

/-- Strictly rank-increasing edges of `J(L)`. -/
inductive JUp (L : Nat) : JVert L → JVert L → Prop where
  | spine_step (j : Nat) (hj : j + 1 ≤ DParam L) :
      JUp L (.spine j (by omega)) (.spine (j + 1) hj)
  | spine_to_word (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (hj8 : j ≠ 8)
      (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)) :
      JUp L (.spine (j - 1) (by omega)) (.word j hj7 hjD w hlen)
  | word_to_top (hj7 : 7 ≤ DParam L - 1) (hjD : DParam L - 1 ≤ DParam L - 1)
      (w : Word L) (hlen : w.letters.length ≤ max 1 ((DParam L - 1) / hParam L)) :
      JUp L (.word (DParam L - 1) hj7 hjD w hlen) (.spine (DParam L) (Nat.le_refl _))
  | word_repeat (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParam L - 1)
      (w : Word L) (hlen₁ : w.letters.length ≤ max 1 (j / hParam L))
      (hlen₂ : w.letters.length ≤ max 1 ((j + 1) / hParam L)) :
      JUp L (.word j hj7 (by omega) w hlen₁) (.word (j + 1) (by omega) hjD w hlen₂)
  | word_insert (j : Nat) (hj7 : 7 ≤ j) (hjD : j + 1 ≤ DParam L - 1)
      (w₁ w₂ : Word L) (hlen₁ : w₁.letters.length ≤ max 1 (j / hParam L))
      (hlen₂ : w₂.letters.length ≤ max 1 ((j + 1) / hParam L))
      (hins : IsInsert w₁.letters w₂.letters) :
      JUp L (.word j hj7 (by omega) w₁ hlen₁) (.word (j + 1) (by omega) hjD w₂ hlen₂)

theorem JUp.rank_succ {L : Nat} {hL : 4 ≤ L} {u v : JVert L} (h : JUp L u v) :
    v.rank = u.rank + 1 := by
  cases h with
  | spine_step _ _ => rfl
  | spine_to_word j hj7 _ _ _ _ => simp only [JVert.rank]; omega
  | word_to_top _ _ _ _ =>
    simp only [JVert.rank]
    have hD := DParam_ge hL
    have hh := hParam_ge hL
    omega
  | word_repeat _ _ _ _ _ _ => rfl
  | word_insert _ _ _ _ _ _ _ _ => rfl

/-- Undirected adjacency of `J(L)`. -/
def JAdj (L : Nat) (u v : JVert L) : Prop :=
  JUp L u v ∨ JUp L v u

/-- Helper: valid word vertices at a fixed rank `j` (`7 ≤ j ≤ D - 1`). -/
def wordsAtRank {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) :
    List (Word L) → List (JVert L)
  | [] => []
  | w :: rest =>
    if hlen : w.letters.length ≤ max 1 (j / hParam L) then
      JVert.word j hj7 hjD w hlen :: wordsAtRank j hj7 hjD rest
    else
      wordsAtRank j hj7 hjD rest

theorem wordsAtRank_length_le {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    (ws : List (Word L)) : (wordsAtRank j hj7 hjD ws).length ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w rest ih =>
    simp only [wordsAtRank, List.length_cons]
    split
    · simp only [List.length_cons]; omega
    · omega

theorem mem_wordsAtRank_iff {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    (ws : List (Word L)) (v : JVert L) :
    v ∈ wordsAtRank j hj7 hjD ws ↔
      ∃ (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)),
        w ∈ ws ∧ v = JVert.word j hj7 hjD w hlen := by
  induction ws with
  | nil => simp [wordsAtRank]
  | cons w rest ih =>
    simp only [wordsAtRank]
    split
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨w', hlen', hw', rfl⟩)
        · exact ⟨w, ‹_›, Or.inl rfl, rfl⟩
        · exact ⟨w', hlen', Or.inr hw', rfl⟩
      · rintro ⟨w', hlen', rfl | hw', rfl⟩
        · left; rfl
        · right; exact ⟨w', hlen', hw', rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨w', hlen', hw', rfl⟩
        exact ⟨w', hlen', List.Mem.tail w hw', rfl⟩
      · rintro ⟨w', hlen', hw', rfl⟩
        cases hw' with
        | head => exact absurd hlen' ‹_›
        | tail _ hmem => exact ⟨w', hlen', hmem, rfl⟩

theorem wordsAtRank_nodup {L : Nat} (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1)
    {ws : List (Word L)} (h : ws.Nodup) : (wordsAtRank j hj7 hjD ws).Nodup := by
  induction ws with
  | nil => simp [wordsAtRank]
  | cons w rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hw, hrest⟩
    simp only [wordsAtRank]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      rw [mem_wordsAtRank_iff] at hmem
      rcases hmem with ⟨w', _, hw', heq⟩
      cases heq
      exact hw hw'
    · exact ih hrest

/-- All spine vertices `p_0 .. p_D`. -/
def allSpineVerts (L : Nat) : List (JVert L) :=
  (finList (DParam L + 1)).map (fun j => JVert.spine j.val (by omega))

/-- All word vertices across ranks `7 .. D - 1`. -/
def allWordVerts (L : Nat) : List (JVert L) :=
  (finList (DParam L)).flatMap (fun j =>
    if hj7 : 7 ≤ j.val then
      wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)
    else [])

/-- Complete duplicate-free vertex enumeration of `J(L)`. -/
def allJVerts (L : Nat) : List (JVert L) :=
  allSpineVerts L ++ allWordVerts L

theorem allSpineVerts_nodup (L : Nat) : (allSpineVerts L).Nodup := by
  unfold allSpineVerts
  exact nodup_map_inj (f := fun j : Fin (DParam L + 1) => JVert.spine j.val (by omega))
    (fun a b hab => Fin.ext (congrArg JVert.rank hab)) (finList_nodup _)

theorem allWordVerts_nodup (L : Nat) : (allWordVerts L).Nodup := by
  unfold allWordVerts
  have aux : ∀ (js : List (Fin (DParam L))), js.Nodup →
      (js.flatMap (fun j =>
        if hj7 : 7 ≤ j.val then
          wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)
        else [])).Nodup := by
    intro js hjs
    induction js with
    | nil => simp
    | cons j t ih =>
      rw [List.nodup_cons] at hjs
      rcases hjs with ⟨hj, ht⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih ht, ?_⟩
      · split
        · exact wordsAtRank_nodup _ _ _ (allWords_nodup L)
        · simp
      · intro x hx y hy hxy
        subst hxy
        split at hx
        · rw [mem_wordsAtRank_iff] at hx
          rcases hx with ⟨w₁, _, _, rfl⟩
          rw [List.mem_flatMap] at hy
          rcases hy with ⟨j₂, hj₂, hmem⟩
          split at hmem
          · rw [mem_wordsAtRank_iff] at hmem
            rcases hmem with ⟨w₂, _, _, heq⟩
            have hjeq : j₂ = j := Fin.ext (congrArg JVert.rank heq).symm
            exact hj (hjeq ▸ hj₂)
          · cases hmem
        · cases hx
  exact aux (finList (DParam L)) (finList_nodup _)

theorem allJVerts_nodup (L : Nat) : (allJVerts L).Nodup := by
  unfold allJVerts
  rw [List.nodup_append]
  refine ⟨allSpineVerts_nodup L, allWordVerts_nodup L, ?_⟩
  intro x hx y hy hxy
  subst hxy
  unfold allSpineVerts at hx
  rw [List.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩
  unfold allWordVerts at hy
  rw [List.mem_flatMap] at hy
  rcases hy with ⟨k, _, hmem⟩
  split at hmem
  · rw [mem_wordsAtRank_iff] at hmem
    rcases hmem with ⟨_, _, _, heq⟩
    cases heq
  · cases hmem

theorem mem_allJVerts {L : Nat} (hL : 4 ≤ L) (v : JVert L) : v ∈ allJVerts L := by
  unfold allJVerts
  rw [List.mem_append]
  cases v with
  | spine j hj =>
    left
    unfold allSpineVerts
    rw [List.mem_map]
    exact ⟨⟨j, by omega⟩, mem_finList _, rfl⟩
  | word j hj7 hjD w hlen =>
    right
    unfold allWordVerts
    rw [List.mem_flatMap]
    have hD := DParam_ge hL
    have hh := hParam_ge hL
    have hjlt : j < DParam L := by omega
    refine ⟨⟨j, hjlt⟩, mem_finList _, ?_⟩
    simp only [hj7, dite_true]
    rw [mem_wordsAtRank_iff]
    exact ⟨w, hlen, mem_allWords (by omega) w, rfl⟩

/-- Bound on total number of word vertices: `(allWordVerts L).length ≤ D * m^(m + 1)`. -/
theorem allWordVerts_length_le {L : Nat} (hL : 4 ≤ L) :
    (allWordVerts L).length ≤ DParam L * (mParam L) ^ (mParam L + 1) := by
  unfold allWordVerts
  rw [← total_const_one, total_flatMap]
  have hle : BipartiteBalance.total (finList (DParam L)) (fun j =>
      BipartiteBalance.total (if hj7 : 7 ≤ j.val then wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L) else [])
        (fun _ => 1)) ≤
      BipartiteBalance.total (finList (DParam L)) (fun _ => 1 * (mParam L) ^ (mParam L + 1)) := by
    apply total_le_total
    intro j _
    rw [Nat.one_mul]
    split
    · rw [total_const_one]
      exact Nat.le_trans (wordsAtRank_length_le _ _ _ _) (allWords_length_le hL)
    · rw [total_nil]; exact Nat.zero_le _
  rw [total_scale_right, total_const_one, finList_length] at hle
  exact hle

/-- The finite simple undirected word-insertion graph `J(L)`. -/
def JGraph (L : Nat) (hL : 4 ≤ L) : Graph (JVert L) where
  verts := allJVerts L
  nodup := allJVerts_nodup L
  complete := mem_allJVerts hL
  adj := JAdj L
  irrefl := by
    intro v h
    rcases h with hup | hup <;> { have hr := JUp.rank_succ (hL := hL) hup; omega }
  symm := fun h => h.symm

theorem JGraph_rank_valid {L : Nat} (hL : 4 ≤ L) :
    ValidRank (JGraph L hL) JVert.rank := by
  intro u v h
  rcases h with hup | hdn
  · exact Or.inl (JUp.rank_succ (hL := hL) hup)
  · exact Or.inr (JUp.rank_succ (hL := hL) hdn)

theorem JGraph_bipartite {L : Nat} (hL : 4 ≤ L) : Bipartite (JGraph L hL) := by
  refine ⟨fun v => decide (v.rank % 2 = 0), ?_⟩
  intro u v h
  rcases JGraph_rank_valid hL u v h with hup | hdn
  · intro heq
    by_cases hu : u.rank % 2 = 0
    · have hv : ¬ (v.rank % 2 = 0) := by omega
      simp [hu, hv] at heq
    · have hv : v.rank % 2 = 0 := by omega
      simp [hu, hv] at heq
  · intro heq
    by_cases hv : v.rank % 2 = 0
    · have hu : ¬ (u.rank % 2 = 0) := by omega
      simp [hu, hv] at heq
    · have hu : u.rank % 2 = 0 := by omega
      simp [hu, hv] at heq

/-! ## 7. Connectivity, Single-Letter Ranks 7–9, Degree-2 Centers, Letter Persistence, and Insertion Paths -/

/-- Helper constructors for spine and single-letter word vertices. -/
def spineV {L : Nat} (j : Nat) (hj : j ≤ DParam L) : JVert L := JVert.spine j hj
def p0 (L : Nat) : JVert L := JVert.spine 0 (Nat.zero_le _)
def pD (L : Nat) : JVert L := JVert.spine (DParam L) (Nat.le_refl _)

def singleWord {L : Nat} (a : Letter L) : Word L where
  letters := [a]
  ne_nil := by simp
  nodup := by simp
  dur_le := by
    simp only [wordDurNum, total_cons, total_nil, Nat.add_zero, durNum, BParam]
    exact Nat.pow_le_pow_right (by omega) (by omega)

theorem JVert.word_eq_cast {L : Nat} {j₁ j₂ : Nat}
    {hj7₁ : 7 ≤ j₁} {hjD₁ : j₁ ≤ DParam L - 1} {w₁ : Word L} {hlen₁ : w₁.letters.length ≤ max 1 (j₁ / hParam L)}
    {hj7₂ : 7 ≤ j₂} {hjD₂ : j₂ ≤ DParam L - 1} {w₂ : Word L} {hlen₂ : w₂.letters.length ≤ max 1 (j₂ / hParam L)}
    (hj : j₁ = j₂) (hw : w₁ = w₂) :
    JVert.word j₁ hj7₁ hjD₁ w₁ hlen₁ = JVert.word j₂ hj7₂ hjD₂ w₂ hlen₂ := by
  subst hj; subst hw; rfl

theorem singleWord_len_le {L : Nat} (a : Letter L) (k : Nat) :
    (singleWord a).letters.length ≤ max 1 k :=
  Nat.le_max_left 1 k

def word7 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 7 (Nat.le_refl 7)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

def word8 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 8 (by omega)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

def word9 {L : Nat} (hL : 4 ≤ L) (a : Letter L) : JVert L :=
  JVert.word 9 (by omega)
    (by have := DParam_ge hL; have := hParam_ge hL; omega)
    (singleWord a) (singleWord_len_le a _)

/-- For `j < 2 * h`, `max 1 (j / h) = 1`, so any word vertex at rank `j < 2 * h` has length 1. -/
theorem word_len_one_of_lt_2h {L : Nat} {j : Nat} (hL : 4 ≤ L) (hj : j < 2 * hParam L)
    (w : Word L) (hlen : w.letters.length ≤ max 1 (j / hParam L)) :
    w.letters.length = 1 := by
  have hh := hParam_ge hL
  have hdiv_lt : j / hParam L < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv : j / hParam L ≤ 1 := by omega
  have hmax : max 1 (j / hParam L) = 1 := by omega
  have hpos : 1 ≤ w.letters.length := by
    cases h : w.letters with
    | nil => exact absurd h w.ne_nil
    | cons _ _ => simp
  omega

/-- Exact neighborhood of `[8, a]`: ONLY `[7, a]` and `[9, a]`! -/
theorem rank8_adj_iff {L : Nat} (hL : 4 ≤ L) (a : Letter L) (v : JVert L) :
    JAdj L (word8 hL a) v ↔ v = word7 hL a ∨ v = word9 hL a := by
  have hh := hParam_ge hL
  have hD := DParam_ge hL
  constructor
  · intro hadj
    rcases hadj with hup | hdn
    · generalize hu : word8 hL a = u at hup
      cases hup with
      | spine_step _ _ => cases hu
      | spine_to_word _ _ _ _ _ _ => cases hu
      | word_to_top hj7 hjD w hlen =>
        have hr := congrArg JVert.rank hu
        simp only [word8, JVert.rank] at hr
        omega
      | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
        cases hu
        right; rfl
      | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
        cases hu
        have hlen2 := word_len_one_of_lt_2h hL (by omega) w₂ hlen₂
        have hinslen := hins.length_eq
        simp [singleWord] at hinslen
        omega
    · generalize hu : word8 hL a = u at hdn
      cases hdn with
      | spine_step _ _ => cases hu
      | spine_to_word j hj7 hjD hj8 w hlen =>
        have hr := congrArg JVert.rank hu
        simp only [word8, JVert.rank] at hr
        exact absurd hr.symm hj8
      | word_to_top _ _ _ _ => cases hu
      | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
        have hj : j = 7 := by
          have hr := congrArg JVert.rank hu
          simp only [word8, JVert.rank] at hr
          omega
        subst hj
        cases hu
        left; rfl
      | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
        have hw2 : w₂ = singleWord a := by
          cases hu; rfl
        have hpos : 1 ≤ w₁.letters.length := by
          cases h : w₁.letters with
          | nil => exact absurd h w₁.ne_nil
          | cons _ _ => simp
        have hinslen := hins.length_eq
        rw [hw2] at hinslen
        simp only [singleWord, List.length_singleton] at hinslen
        omega
  · rintro (rfl | rfl)
    · right
      exact JUp.word_repeat 7 (Nat.le_refl 7)
        (by omega) (singleWord a)
        (singleWord_len_le a _) (singleWord_len_le a _)
    · left
      exact JUp.word_repeat 8 (by omega)
        (by omega) (singleWord a)
        (singleWord_len_le a _) (singleWord_len_le a _)

/-- Walk along the spine between any two spine ranks `j₁ ≤ j₂`. -/
theorem spine_walk_le {L : Nat} (hL : 4 ≤ L) {j₁ j₂ : Nat} (hle : j₁ ≤ j₂) (hj₂ : j₂ ≤ DParam L) :
    Walk (JGraph L hL) (JVert.spine j₁ (Nat.le_trans hle hj₂)) (JVert.spine j₂ hj₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact Walk.refl _
  | succ r ih =>
    have hstep : Walk (JGraph L hL)
        (JVert.spine (j₁ + r) (by omega)) (JVert.spine (j₁ + r + 1) hj₂) :=
      Walk.step (Or.inl (JUp.spine_step (j₁ + r) hj₂)) (Walk.refl _)
    exact (ih (by omega) (by omega)).trans hstep

/-- Every vertex of `J(L)` has a walk from `p_0`, hence `J(L)` is connected! -/
theorem JGraph_connected {L : Nat} (hL : 4 ≤ L) : Connected (JGraph L hL) := by
  have hfrom0 : ∀ v : JVert L, Walk (JGraph L hL) (p0 L) v := by
    intro v
    cases v with
    | spine j hj => exact spine_walk_le hL (Nat.zero_le j) hj
    | word j hj7 hjD w hlen =>
      by_cases hj8 : j = 8
      · subst hj8
        have hlen1 := word_len_one_of_lt_2h hL (by have := hParam_ge hL; omega) w hlen
        cases hwl : w.letters with
        | nil => exact absurd hwl w.ne_nil
        | cons a t =>
          cases t with
          | cons _ _ => simp [hwl] at hlen1
          | nil =>
            have hweq : w = singleWord a := Word.ext hwl
            subst hweq
            have h1 := spine_walk_le hL (j₁ := 0) (j₂ := 6) (by omega)
              (by have := DParam_ge hL; have := hParam_ge hL; omega)
            have h2 : Walk (JGraph L hL) (JVert.spine 6 (by have := DParam_ge hL; have := hParam_ge hL; omega))
                (word7 hL a) :=
              Walk.step (Or.inl (JUp.spine_to_word 7 (Nat.le_refl 7)
                (by have := DParam_ge hL; have := hParam_ge hL; omega) (by omega)
                (singleWord a) (singleWord_len_le a _))) (Walk.refl _)
            have h3 : Walk (JGraph L hL) (word7 hL a) (JVert.word 8 hj7 hjD (singleWord a) hlen) :=
              Walk.step (Or.inl (JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a)
                (singleWord_len_le a _) hlen)) (Walk.refl _)
            exact (h1.trans h2).trans h3
      · have h1 := spine_walk_le hL (j₁ := 0) (j₂ := j - 1) (by omega) (by omega)
        have h2 : Walk (JGraph L hL) (JVert.spine (j - 1) (by omega)) (JVert.word j hj7 hjD w hlen) :=
          Walk.step (Or.inl (JUp.spine_to_word j hj7 hjD hj8 w hlen)) (Walk.refl _)
        exact h1.trans h2
  intro u v
  exact (hfrom0 u).symm.trans (hfrom0 v)

/-- Strictly increasing path in `J(L)` (0 or more `JUp` steps). -/
inductive JUpPath (L : Nat) : JVert L → JVert L → Prop where
  | refl (v : JVert L) : JUpPath L v v
  | step {u v w : JVert L} : JUp L u v → JUpPath L v w → JUpPath L u w

theorem JUpPath.trans {L : Nat} {u v w : JVert L}
    (h1 : JUpPath L u v) (h2 : JUpPath L v w) : JUpPath L u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact JUpPath.step hs (ih h2)

theorem JUpPath.rank_le {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (h : JUpPath L u v) :
    u.rank ≤ v.rank := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih =>
    have hr := JUp.rank_succ (hL := hL) hs
    omega

/-- Letter persistence along increasing paths staying strictly below rank `D`:
    starting at any word vertex `[j₀, w₀]`, any vertex `v` reachable by `JUpPath`
    with `v.rank < D` is a word vertex `[j, w]` carrying every letter of `w₀`! -/
theorem letter_persistence {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (hp : JUpPath L u v) :
    ∀ {j₀ hj7₀ hjD₀ w₀ hlen₀}, u = JVert.word j₀ hj7₀ hjD₀ w₀ hlen₀ →
    v.rank < DParam L →
    ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen ∧
      ∀ a ∈ w₀.letters, a ∈ w.letters := by
  induction hp with
  | refl x =>
    intro j₀ hj7₀ hjD₀ w₀ hlen₀ heq _
    exact ⟨j₀, hj7₀, hjD₀, w₀, hlen₀, heq, fun a ha => ha⟩
  | @step x y z hxy hyz ih =>
    intro j₀ hj7₀ hjD₀ w₀ hlen₀ hxeq hzlt
    subst hxeq
    cases hxy with
    | word_to_top _ _ _ _ =>
      have hle := JUpPath.rank_le hL hyz
      have htop : (JVert.spine (DParam L) (Nat.le_refl _)).rank = DParam L := rfl
      rw [htop] at hle
      omega
    | word_repeat j hj7 hjD w hlen₁ hlen₂ =>
      exact ih rfl hzlt
    | word_insert j hj7 hjD w₁ w₂ hlen₁ hlen₂ hins =>
      rcases ih rfl hzlt with ⟨jf, hj7f, hjDf, wf, hlenf, hz_eq, hsub⟩
      exact ⟨jf, hj7f, hjDf, wf, hlenf, hz_eq, fun a ha => hsub a (hins.mem_subset a ha)⟩

/-- Repeating a word upward along `JUpPath` from rank `j₁` to `j₂` (`j₁ ≤ j₂ ≤ D - 1`). -/
theorem word_repeat_path {L : Nat} {j₁ j₂ : Nat}
    (hj7 : 7 ≤ j₁) (hle : j₁ ≤ j₂) (hjD : j₂ ≤ DParam L - 1)
    (w : Word L) (hlen₁ : w.letters.length ≤ max 1 (j₁ / hParam L)) :
    ∃ hlen₂, JUpPath L (JVert.word j₁ hj7 (by omega) w hlen₁)
                       (JVert.word j₂ (by omega) hjD w hlen₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact ⟨hlen₁, JUpPath.refl _⟩
  | succ r ih =>
    rcases ih (by omega) (by omega) with ⟨hlen_r, hp⟩
    have hdiv : (j₁ + r) / hParam L ≤ (j₁ + r + 1) / hParam L :=
      Nat.div_le_div_right (by omega)
    have hlen_next : w.letters.length ≤ max 1 ((j₁ + r + 1) / hParam L) := by omega
    exact ⟨hlen_next, hp.trans (JUpPath.step
      (JUp.word_repeat (j₁ + r) (by omega) hjD w hlen_r hlen_next) (JUpPath.refl _))⟩

/-- Inserting the remaining letters of a valid word `w` one per step starting from `[m*h, [a]]`
    (for any `a ∈ w.letters`) yields a `JUpPath` to `[m*h + |w| - 1, w]`! -/
theorem word_insert_from_single {L : Nat} (hL : 4 ≤ L) (w : Word L) {a : Letter L}
    (ha : a ∈ w.letters) :
    let j0 := mParam L * hParam L
    let jf := j0 + (w.letters.length - 1)
    ∃ (hj7₀ : 7 ≤ j0) (hjD₀ : j0 ≤ DParam L - 1)
      (hlen₀ : (singleWord a).letters.length ≤ max 1 (j0 / hParam L))
      (hj7f : 7 ≤ jf) (hjDf : jf ≤ DParam L - 1)
      (hlenf : w.letters.length ≤ max 1 (jf / hParam L)),
      JUpPath L (JVert.word j0 hj7₀ hjD₀ (singleWord a) hlen₀)
                (JVert.word jf hj7f hjDf w hlenf) := by
  have hm := mParam_ge_eight hL
  have hh := hParam_ge hL
  have hD := DParam_ge hL
  have hwlen : w.letters.length ≤ mParam L := w.length_le_m (by omega)
  have hj0_ge : 7 ≤ mParam L * hParam L := by
    have : 8 * 256 ≤ mParam L * hParam L := Nat.mul_le_mul hm hh
    omega
  have hjf_le : mParam L * hParam L + (w.letters.length - 1) ≤ DParam L - 1 := by
    have hD_eq : DParam L = mParam L * hParam L + 3 * hParam L := by
      unfold DParam; exact Nat.add_mul (mParam L) 3 (hParam L)
    have hwm_lt : w.letters.length ≤ hParam L := by
      have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self (mParam L)
      unfold hParam; rw [Nat.pow_two]; omega
    omega
  -- Prove by induction on `n = pre.length + post.length` for `pre ++ a :: post = w.letters`:
  -- we build a `JUpPath` from `[m*h, [a]]` to `[m*h + cur.length - 1, cur]` for any sublist `cur` of `w` containing `a`.
  -- Specifically, insert `pre` in reverse at the front, then `post` at the back!
  rcases List.append_of_mem ha with ⟨pre, post, hw_eq⟩
  -- Helper: any sublist of `w.letters` that is nonempty and `Nodup` has `wordDurNum ≤ BParam L`.
  have sub_dur : ∀ (xs : List (Letter L)), xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      wordDurNum xs ≤ BParam L := by
    intro xs hxn hsub
    have hle : wordDurNum xs ≤ wordDurNum w.letters := by
      -- sum over xs ≤ sum over w.letters since both Nodup and xs ⊆ w.letters
      have aux : ∀ (us vs : List (Letter L)), us.Nodup → vs.Nodup → (∀ u ∈ us, u ∈ vs) →
          BipartiteBalance.total us durNum ≤ BipartiteBalance.total vs durNum := by
        intro us vs hus hvs hsub'
        induction us generalizing vs with
        | nil => exact Nat.zero_le _
        | cons u ur ih =>
          rw [List.nodup_cons] at hus
          rcases hus with ⟨hu_not, hur_nodup⟩
          have hu_in : u ∈ vs := hsub' u (List.Mem.head ur)
          rcases List.append_of_mem hu_in with ⟨v1, v2, rfl⟩
          have hvs' : (v1 ++ v2).Nodup := by
            rw [List.nodup_append] at hvs ⊢
            rcases hvs with ⟨hv1, hv2u, hdisj⟩
            rw [List.nodup_cons] at hv2u
            refine ⟨hv1, hv2u.2, fun x hx y hy => hdisj x hx y (List.Mem.tail u hy)⟩
          have hur_sub : ∀ x ∈ ur, x ∈ v1 ++ v2 := by
            intro x hx
            have hxin := hsub' x (List.Mem.tail u hx)
            rw [List.mem_append, List.mem_cons] at hxin
            rw [List.mem_append]
            rcases hxin with h1 | rfl | h2
            · exact Or.inl h1
            · exact absurd hx hu_not
            · exact Or.inr h2
          have hrec := ih (v1 ++ v2) hur_nodup hvs' hur_sub
          rw [total_cons, total_append, total_cons]
          rw [total_append] at hrec
          omega
      exact aux xs w.letters hxn w.nodup hsub
    exact Nat.le_trans hle w.dur_le
  -- Helper: any nonempty sublist `cur` of `w.letters` has valid `hlen` at rank `m*h + k`.
  have div_ge_m : ∀ k, mParam L ≤ (mParam L * hParam L + k) / hParam L := by
    intro k
    have hhpos : 0 < hParam L := by omega
    have h1 : mParam L * hParam L ≤ mParam L * hParam L + k := Nat.le_add_right _ _
    have h2 : (mParam L * hParam L) / hParam L = mParam L := Nat.mul_div_cancel (mParam L) hhpos
    have h3 : (mParam L * hParam L) / hParam L ≤ (mParam L * hParam L + k) / hParam L :=
      Nat.div_le_div_right h1
    omega
  -- Helper: any nonempty duplicate-free list `xs` contained in `w.letters` forms a valid `Word L`
  -- of length `≤ mParam L`, hence valid at any rank `j ≥ mParam L * hParam L`.
  have mkSubWord : ∀ (xs : List (Letter L)), xs ≠ [] → xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      ∃ w' : Word L, w'.letters = xs := by
    intro xs hne hnd hsub
    exact ⟨Word.mk xs hne hnd (sub_dur xs hnd hsub), rfl⟩
  have sub_len_le_m : ∀ (xs : List (Letter L)), xs.Nodup → (∀ x ∈ xs, x ∈ w.letters) →
      xs.length ≤ mParam L := by
    intro xs hnd hsub
    have hdur := sub_dur xs hnd hsub
    have h1 : xs.length ≤ wordDurNum xs := by
      rw [← total_const_one]
      exact total_le_total xs (fun _ => 1) durNum (fun x _ => durNum_pos x)
    have h2 : xs.length ≤ BParam L := Nat.le_trans h1 hdur
    unfold BParam mParam at *
    have hpow := two_pow_pred_double (show 1 ≤ L by omega)
    have hp := two_pow_pos (L - 1)
    omega
  -- Lemma A: Prepend elements of `p` onto `cur` (starting at `[m*h, cur]`)
  have hprepend : ∀ (p cur : List (Letter L)) (w_cur : Word L),
      w_cur.letters = cur →
      (p ++ cur).Nodup →
      (∀ x ∈ p ++ cur, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParam L * hParam L ≤ j) (hjD : j + p.length ≤ DParam L - 1)
        (hlen_cur : w_cur.letters.length ≤ max 1 (j / hParam L)),
      ∃ (w_res : Word L) (hlen_res : w_res.letters.length ≤ max 1 ((j + p.length) / hParam L)),
        w_res.letters = p ++ cur ∧
        JUpPath L (JVert.word j (by omega) (by omega) w_cur hlen_cur)
                  (JVert.word (j + p.length) (by omega) hjD w_res hlen_res) := by
    intro p
    induction p with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlen_cur
      exact ⟨w_cur, hlen_cur, hcur, JUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlen_cur
      rw [List.cons_append, List.nodup_cons] at hnd
      have hsub_rest : ∀ y ∈ rest ++ cur, y ∈ w.letters :=
        fun y hy => hsub y (List.Mem.tail x hy)
      rcases ih cur w_cur hcur hnd.2 hsub_rest j hj0 (by simp at hjD; omega) hlen_cur with
        ⟨w_mid, hlen_mid, hmid_eq, hpath_mid⟩
      have hne_res : x :: (rest ++ cur) ≠ [] := by simp
      have hnd_res : (x :: (rest ++ cur)).Nodup := List.nodup_cons.mpr hnd
      rcases mkSubWord (x :: (rest ++ cur)) hne_res hnd_res hsub with ⟨w_res, hres_eq⟩
      have hres_len : w_res.letters.length ≤ mParam L := by
        rw [hres_eq]; exact sub_len_le_m _ hnd_res hsub
      have hdiv_ge : mParam L ≤ (j + (x :: rest).length) / hParam L := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj0
        have := div_ge_m (k + (x :: rest).length)
        have heq : mParam L * hParam L + k + (x :: rest).length = mParam L * hParam L + (k + (x :: rest).length) := by omega
        rw [heq]; exact this
      have hlen_res : w_res.letters.length ≤ max 1 ((j + (x :: rest).length) / hParam L) := by omega
      have hins : IsInsert w_mid.letters w_res.letters := by
        refine ⟨[], rest ++ cur, x, ?_, ?_⟩
        · simpa using hmid_eq
        · simpa using hres_eq
      have hidx : (j + rest.length) + 1 = j + (x :: rest).length := by simp; omega
      have hstep : JUp L
          (JVert.word (j + rest.length) (by omega) (by simp at hjD; omega) w_mid hlen_mid)
          (JVert.word (j + (x :: rest).length) (by omega) hjD w_res hlen_res) := by
        have hstep0 : JUp L
            (JVert.word (j + rest.length) (by omega) (by simp at hjD; omega) w_mid hlen_mid)
            (JVert.word ((j + rest.length) + 1) (by omega) (by omega) w_res (by rw [hidx]; exact hlen_res)) :=
          JUp.word_insert (j + rest.length) (by omega) (by omega)
            w_mid w_res hlen_mid (by rw [hidx]; exact hlen_res) hins
        have heqV := JVert.word_eq_cast (L := L)
          (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := by rw [hidx]; exact hlen_res)
          (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := hlen_res) hidx rfl
        rw [← heqV]
        exact hstep0
      exact ⟨w_res, hlen_res, hres_eq, hpath_mid.trans (JUpPath.step hstep (JUpPath.refl _))⟩
  -- Lemma B: Append elements of `q` onto `cur` (starting at rank `j ≥ m*h`)
  have happend : ∀ (q cur : List (Letter L)) (w_cur : Word L),
      w_cur.letters = cur →
      (cur ++ q).Nodup →
      (∀ x ∈ cur ++ q, x ∈ w.letters) →
      ∀ (j : Nat) (hj0 : mParam L * hParam L ≤ j) (hjD : j + q.length ≤ DParam L - 1)
        (hlen_cur : w_cur.letters.length ≤ max 1 (j / hParam L)),
      ∃ (w_res : Word L) (hlen_res : w_res.letters.length ≤ max 1 ((j + q.length) / hParam L)),
        w_res.letters = cur ++ q ∧
        JUpPath L (JVert.word j (by omega) (by omega) w_cur hlen_cur)
                  (JVert.word (j + q.length) (by omega) hjD w_res hlen_res) := by
    intro q
    induction q with
    | nil =>
      intro cur w_cur hcur _ _ j hj0 hjD hlen_cur
      simp only [List.append_nil, List.length_nil, Nat.add_zero]
      exact ⟨w_cur, hlen_cur, hcur, JUpPath.refl _⟩
    | cons x rest ih =>
      intro cur w_cur hcur hnd hsub j hj0 hjD hlen_cur
      have hcurx_eq : (cur ++ [x]) ++ rest = cur ++ x :: rest := by simp [List.append_assoc]
      have hnd_cx : (cur ++ [x]).Nodup := by
        have h := hnd; rw [← hcurx_eq, List.nodup_append] at h; exact h.1
      have hsub_cx : ∀ y ∈ cur ++ [x], y ∈ w.letters := by
        intro y hy; apply hsub; rw [← hcurx_eq, List.mem_append]; exact Or.inl hy
      have hne_cx : cur ++ [x] ≠ [] := by simp
      rcases mkSubWord (cur ++ [x]) hne_cx hnd_cx hsub_cx with ⟨w_next, hnext_eq⟩
      have hnext_len : w_next.letters.length ≤ mParam L := by
        rw [hnext_eq]; exact sub_len_le_m _ hnd_cx hsub_cx
      have hdiv_ge : mParam L ≤ (j + 1) / hParam L := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj0
        have := div_ge_m (k + 1)
        have heq : mParam L * hParam L + k + 1 = mParam L * hParam L + (k + 1) := by omega
        rw [heq]; exact this
      have hlen_next : w_next.letters.length ≤ max 1 ((j + 1) / hParam L) := by omega
      have hins : IsInsert w_cur.letters w_next.letters := by
        refine ⟨cur, [], x, ?_, ?_⟩
        · simpa using hcur
        · simpa using hnext_eq
      have hstep : JUp L
          (JVert.word j (by omega) (by simp at hjD; omega) w_cur hlen_cur)
          (JVert.word (j + 1) (by omega) (by simp at hjD; omega) w_next hlen_next) :=
        JUp.word_insert j (by omega) (by simp at hjD; omega) w_cur w_next hlen_cur hlen_next hins
      have hidx : (j + 1) + rest.length = j + (x :: rest).length := by simp; omega
      rcases ih (cur ++ [x]) w_next hnext_eq (hcurx_eq ▸ hnd) (fun y hy => hsub y (hcurx_eq ▸ hy))
          (j + 1) (by omega) (by omega) hlen_next with
        ⟨w_res, hlen_res, hres_eq, hpath_rest⟩
      refine ⟨w_res, by rw [← hidx]; exact hlen_res, by rw [hres_eq, hcurx_eq], ?_⟩
      have heqV := JVert.word_eq_cast (L := L)
        (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := hlen_res)
        (hj7₂ := by omega) (hjD₂ := hjD) (hlen₂ := by rw [← hidx]; exact hlen_res) hidx rfl
      rw [← heqV]
      exact JUpPath.step hstep hpath_rest
  -- Combine Lemma A (prepend `pre` to `[a]`) and Lemma B (append `post` to `pre ++ [a]`)!
  have hpre_nd : (pre ++ [a]).Nodup := by
    have h : (pre ++ [a]) ++ post = w.letters := by simp [hw_eq, List.append_assoc]
    have hnd := w.nodup; rw [← h, List.nodup_append] at hnd; exact hnd.1
  have hpre_sub : ∀ x ∈ pre ++ [a], x ∈ w.letters := by
    intro x hx
    rw [hw_eq, List.mem_append, List.mem_cons]
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl rfl)
  have hlen_tot : w.letters.length - 1 = pre.length + post.length := by
    rw [hw_eq, List.length_append, List.length_cons]; omega
  rcases hprepend pre [a] (singleWord a) rfl hpre_nd hpre_sub
      (mParam L * hParam L) (Nat.le_refl _) (by omega) (singleWord_len_le a _) with
    ⟨w_mid, hlen_mid, hmid_eq, hpath1⟩
  have hfull_eq : (pre ++ [a]) ++ post = w.letters := by simp [hw_eq, List.append_assoc]
  rcases happend post (pre ++ [a]) w_mid hmid_eq (hfull_eq ▸ w.nodup) (fun x hx => hfull_eq ▸ hx)
      (mParam L * hParam L + pre.length) (by omega) (by omega) hlen_mid with
    ⟨w_res, hlen_res, hres_eq, hpath2⟩
  have hw_res_eq : w_res = w := Word.ext (by rw [hres_eq, hfull_eq])
  have hrank_eq : mParam L * hParam L + pre.length + post.length =
                  mParam L * hParam L + (w.letters.length - 1) := by omega
  have hlen_final : w.letters.length ≤ max 1 ((mParam L * hParam L + (w.letters.length - 1)) / hParam L) := by
    rw [← hrank_eq, ← hw_res_eq]; exact hlen_res
  refine ⟨hj0_ge, by omega, singleWord_len_le a _, by omega, hjf_le, hlen_final, ?_⟩
  have heqV := JVert.word_eq_cast (L := L)
    (hj7₁ := by omega) (hjD₁ := by omega) (hlen₁ := hlen_res)
    (hj7₂ := by omega) (hjD₂ := hjf_le) (hlen₂ := hlen_final) hrank_eq hw_res_eq
  rw [← heqV]
  exact hpath1.trans hpath2

end BipartiteSquare


-- ProductLoss
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


namespace BipartiteSquare

/-!
# Product Unreachability on `J(L) □ J(L)` (`ProductLoss.lean`)
Core Lean 4.34.1 formalization.

Directly instantiates `BipartiteBalance.crossing_count`, `BipartiteBalance.arc_rate`,
`BipartiteBalance.balance_certificate`, and `BipartiteBalance.square_contradiction` from an arbitrary
hypothetical winning play on `Cart (JGraph L hL) (JGraph L hL)` for EVERY `L ≥ 2^21`.
-/

noncomputable section

abbrev PVert (L : Nat) := JVert L × JVert L

def prodRank {L : Nat} (p : PVert L) : Nat := p.1.rank + p.2.rank

theorem prodRank_valid {L : Nat} (hL : 4 ≤ L) :
    ValidRank (Cart (JGraph L hL) (JGraph L hL)) prodRank := by
  intro p q h
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rcases JGraph_rank_valid hL p.2 q.2 h2 with hu | hd
    · left; unfold prodRank; rw [h1, hu]; omega
    · right; unfold prodRank; rw [h1, hd]; omega
  · rcases JGraph_rank_valid hL p.1 q.1 h1 with hu | hd
    · left; unfold prodRank; rw [h2, hu]; omega
    · right; unfold prodRank; rw [h2, hd]; omega

/-! ## 1. Complementary Centers, Board `X0`, Mass, and Initial Weight Bound -/

/-- A vertex `p = (u, v)` is a complementary center iff `u = [8, a]`, `v = [8, b]`, `Comp L a b`. -/
def isCenter {L : Nat} (hL : 4 ≤ L) (p : PVert L) : Prop :=
  ∃ a b : Letter L, Comp L a b ∧ p = (word8 hL a, word8 hL b)

def centerVert {L : Nat} (hL : 4 ≤ L) (a b : Letter L) : PVert L :=
  (word8 hL a, word8 hL b)

theorem word8_inj {L : Nat} {hL : 4 ≤ L} {a₁ a₂ : Letter L}
    (h : word8 hL a₁ = word8 hL a₂) : a₁ = a₂ := by
  unfold word8 at h
  cases h
  rfl

theorem centerVert_inj {L : Nat} {hL : 4 ≤ L} {a₁ b₁ a₂ b₂ : Letter L}
    (h : centerVert hL a₁ b₁ = centerVert hL a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold centerVert at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  exact ⟨word8_inj h1, word8_inj h2⟩

theorem centerVert_rank {L : Nat} (hL : 4 ≤ L) (a b : Letter L) :
    prodRank (centerVert hL a b) = 16 := rfl

def P0Param (L : Nat) : Nat :=
  2 ^ (2 * DParam L) - 24 * UParam * BParam L - 1

/-- Key numerical inequalities for `L ≥ 2^21`:
    `24 * U * B ≤ 3 * L * B * U < 2^(2D - 3)` and `2 < P0`. -/
theorem L_ge_2pow21_bounds {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    4 ≤ L ∧
    24 * UParam < 3 * L ∧
    24 * UParam * BParam L ≤ 3 * (L * BParam L) * UParam ∧
    3 * (L * BParam L) * UParam < 2 ^ (2 * DParam L - 3) ∧
    24 * UParam * BParam L + 3 < 2 ^ (2 * DParam L) := by
  have h21 : 2 ^ 21 = 2097152 := rfl
  have hL4 : 4 ≤ L := by omega
  have hU : UParam = 65536 := rfl
  have h24U : 24 * UParam < 3 * L := by omega
  have h24_le : 24 * UParam * BParam L ≤ 3 * (L * BParam L) * UParam := by
    have h1 : 24 * UParam ≤ 3 * L * UParam := by
      have : 24 ≤ 3 * L := by omega
      exact Nat.mul_le_mul_right UParam this
    have h2 : 24 * UParam * BParam L ≤ (3 * L * UParam) * BParam L :=
      Nat.mul_le_mul_right (BParam L) h1
    have h3 : (3 * L * UParam) * BParam L = 3 * (L * BParam L) * UParam := by
      calc (3 * L * UParam) * BParam L
          = 3 * L * (UParam * BParam L) := Nat.mul_assoc _ _ _
        _ = 3 * L * (BParam L * UParam) := by rw [Nat.mul_comm UParam (BParam L)]
        _ = (3 * L * BParam L) * UParam := (Nat.mul_assoc _ _ _).symm
        _ = 3 * (L * BParam L) * UParam := by rw [Nat.mul_assoc 3 L (BParam L)]
    omega
  -- Show `3 * (L * B) * U < 2^(2D - 3)`:
  -- Note `L < 2^L`, `B = 2^(L-1) < 2^L`, `3 * U = 196608 < 2^18`,
  -- so `3 * L * B * U < 2^(18 + 2L)`. Meanwhile `2D - 3 ≥ 2 * (8 * 256) - 3` and `2L < 2^L - 1 = m < h < 2D - 3`.
  have hLB : L * BParam L < 2 ^ (2 * L) := by
    have hLlt : L < 2 ^ L := lt_two_pow L
    have hBle : BParam L ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ L := two_pow_pos L
    calc L * BParam L ≤ L * 2 ^ L := Nat.mul_le_mul_left L hBle
      _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hLlt hpos
      _ = 2 ^ (L + L) := (Nat.pow_add 2 L L).symm
      _ = 2 ^ (2 * L) := by congr 1; omega
  have h3U : 3 * UParam < 2 ^ 18 := by rw [hU]; decide
  have hprod_lt : 3 * (L * BParam L) * UParam < 2 ^ (18 + 2 * L) := by
    have hrew : 3 * (L * BParam L) * UParam = (3 * UParam) * (L * BParam L) := by
      rw [Nat.mul_comm (3 * (L * BParam L)) UParam, ← Nat.mul_assoc, Nat.mul_comm UParam 3, Nat.mul_assoc]
    rw [hrew, Nat.pow_add]
    have hpos : 0 < 2 ^ (2 * L) := two_pow_pos _
    calc (3 * UParam) * (L * BParam L)
        ≤ (3 * UParam) * 2 ^ (2 * L) := Nat.mul_le_mul_left _ (Nat.le_of_lt hLB)
      _ < 2 ^ 18 * 2 ^ (2 * L) := Nat.mul_lt_mul_of_pos_right h3U hpos
  have hexp : 18 + 2 * L ≤ 2 * DParam L - 3 := by
    have hLlt : L < 2 ^ L := lt_two_pow L
    have hm : L ≤ mParam L := by unfold mParam; omega
    have hh : mParam L ≤ hParam L := by
      have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self _
      unfold hParam; rw [Nat.pow_two]; omega
    have hD := DParam_ge hL4
    have hh256 := hParam_ge hL4
    omega
  have h3MU_lt : 3 * (L * BParam L) * UParam < 2 ^ (2 * DParam L - 3) :=
    Nat.lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by omega) hexp)
  have h2d_split : 2 ^ (2 * DParam L) = 8 * 2 ^ (2 * DParam L - 3) := by
    have hD := DParam_ge hL4
    have hh := hParam_ge hL4
    have heq : 2 * DParam L = (2 * DParam L - 3) + 3 := by omega
    rw [heq, Nat.pow_add, Nat.mul_comm]; rfl
  have hpos3 : 1 ≤ 2 ^ (2 * DParam L - 3) := two_pow_pos _
  exact ⟨hL4, h24U, h24_le, h3MU_lt, by omega⟩

/-- The explicit losing board `X0` on `J(L) □ J(L)`:
    `P0` pebbles at `(p0, p0)`, `3` pebbles at every complementary center `([8, a], [8, b])`, `0` elsewhere. -/
def X0 {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then P0Param L
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

theorem p0_not_center {L : Nat} (hL : 4 ≤ L) : ¬ isCenter hL (p0 L, p0 L) := by
  rintro ⟨a, b, _, heq⟩
  have h1 := (Prod.mk.inj heq).1
  cases h1

theorem centerVert_ne_origin {L : Nat} (hL : 4 ≤ L) (a b : Letter L) :
    centerVert hL a b ≠ (p0 L, p0 L) := by
  intro heq
  have h1 := (Prod.mk.inj heq).1
  cases h1

theorem X0_at_origin {L : Nat} (hL : 4 ≤ L) : X0 hL (p0 L, p0 L) = P0Param L := by
  simp [X0]

theorem X0_at_center {L : Nat} (hL : 4 ≤ L) {a b : Letter L} (hcomp : Comp L a b) :
    X0 hL (centerVert hL a b) = 3 := by
  have hne : centerVert hL a b ≠ (p0 L, p0 L) := by
    intro h; have h1 := (Prod.mk.inj h).1; cases h1
  have hc : isCenter hL (centerVert hL a b) := ⟨a, b, hcomp, rfl⟩
  simp [X0, hne, hc]

theorem X0_zero_of_other {L : Nat} (hL : 4 ≤ L) {p : PVert L}
    (h1 : p ≠ (p0 L, p0 L)) (h2 : ¬ isCenter hL p) : X0 hL p = 0 := by
  simp [X0, h1, h2]

/-- Support property: every occupied vertex of `X0` holds `3` or `P0 > 2` pebbles (no 1 or 2). -/
theorem X0_support_no_one_two {L : Nat} (hL21 : 2 ^ 21 ≤ L) (p : PVert L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    X0 hL p = 0 ∨ X0 hL p = 3 ∨ 3 ≤ X0 hL p := by
  have hb := L_ge_2pow21_bounds hL21
  have hP0 : 3 ≤ P0Param L := by unfold P0Param; omega
  dsimp only
  unfold X0
  split
  · right; right; exact hP0
  · split
    · right; left; rfl
    · left; rfl

/-- Helper: summing a function supported only on complementary centers over `(Cart J J).verts`
    equals the double sum over `(allLetters L) × (allLetters L)`! -/
theorem total_over_centers {L : Nat} (hL : 4 ≤ L) (f : PVert L → Nat)
    (hzero : ∀ p, ¬ isCenter hL p → f p = 0) :
    BipartiteBalance.total (Cart (JGraph L hL) (JGraph L hL)).verts f =
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b then f (centerVert hL a b) else 0)) := by
  let G := Cart (JGraph L hL) (JGraph L hL)
  let pairs := (allLetters L).flatMap (fun a => (allLetters L).map (fun b => (a, b)))
  have hpairs_nodup : pairs.Nodup := by
    have aux : ∀ (l₁ l₂ : List (Letter L)), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
      intro l₁ l₂ h₁ h₂
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at h₁
        rcases h₁ with ⟨ha, ht⟩
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj (fun x y hxy => (Prod.mk.inj hxy).2) h₂, ih ht, ?_⟩
        intro x hx y hy hxy; subst hxy
        rw [List.mem_map] at hx; rw [List.mem_flatMap] at hy
        rcases hx with ⟨b₁, _, rfl⟩
        rcases hy with ⟨a₂, ha₂, hm⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨b₂, _, hp⟩
        exact ha ((Prod.mk.inj hp).1 ▸ ha₂)
    exact aux (allLetters L) (allLetters L) (allLetters_nodup L) (allLetters_nodup L)
  let compPairs := pairs.filter (fun ab => decide (Comp L ab.1 ab.2))
  let centerList := compPairs.map (fun ab => centerVert hL ab.1 ab.2)
  have hcl_nodup : centerList.Nodup :=
    nodup_map_inj (fun p₁ p₂ hp => by
      have ⟨h1, h2⟩ := centerVert_inj hp
      exact Prod.ext h1 h2) (nodup_filter_list _ hpairs_nodup)
  -- Every center is in `centerList`, and every element of `centerList` is a center
  have hmem_cl : ∀ p, p ∈ centerList ↔ isCenter hL p := by
    intro p
    constructor
    · intro hp
      rw [List.mem_map] at hp
      rcases hp with ⟨⟨a, b⟩, hab, rfl⟩
      rw [List.mem_filter] at hab
      exact ⟨a, b, of_decide_eq_true hab.2, rfl⟩
    · rintro ⟨a, b, hcomp, rfl⟩
      rw [List.mem_map]
      refine ⟨(a, b), ?_, rfl⟩
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hcomp⟩
      rw [List.mem_flatMap]
      exact ⟨a, mem_allLetters a, List.mem_map.mpr ⟨b, mem_allLetters b, rfl⟩⟩
  -- General permutation/subset sum equality: if `l₁, l₂` are Nodup, `l₂ ⊆ l₁`, and `f` vanishes off `l₂`,
  -- then `total l₁ f = total l₂ f`.
  have hsub_sum : ∀ (l₁ l₂ : List (PVert L)), l₁.Nodup → l₂.Nodup →
      (∀ x ∈ l₂, x ∈ l₁) → (∀ x ∈ l₁, x ∉ l₂ → f x = 0) →
      BipartiteBalance.total l₁ f = BipartiteBalance.total l₂ f := by
    intro l₁ l₂ h₁ h₂ hsub hz
    induction l₂ generalizing l₁ with
    | nil =>
      exact total_eq_zero_of_all_zero l₁ f (fun x hx => hz x hx (by simp))
    | cons c cs ih =>
      rw [List.nodup_cons] at h₂
      rcases h₂ with ⟨hc_not, hcs_nodup⟩
      have hsplit : BipartiteBalance.total l₁ f =
          BipartiteBalance.total l₁ (fun x => if x = c then f c else 0) +
          BipartiteBalance.total l₁ (fun x => if x = c then 0 else f x) := by
        rw [← total_add_fn]
        apply total_congr
        intro x _
        by_cases hxc : x = c
        · subst hxc; simp
        · simp [hxc]
      rw [hsplit, total_ite_eq h₁ (hsub c (List.Mem.head cs)) (f c), total_cons]
      -- Now match the rest on `l₁.filter (· ≠ c)`
      let l₁' := l₁.filter (fun x => decide (x ≠ c))
      have hfilt : BipartiteBalance.total l₁ (fun x => if x = c then 0 else f x) = BipartiteBalance.total l₁' f := by
        clear ih hsub hz h₁ hsplit
        induction l₁ with
        | nil => rfl
        | cons x xr ihx =>
          simp only [l₁', List.filter_cons, total_cons]
          by_cases hxc : x = c
          · have hne : ¬ (x ≠ c) := fun h => h hxc
            have hd' : decide (x ≠ c) = false := decide_eq_false hne
            rw [hd']
            simp only [Bool.false_eq_true, ite_false, hxc, ite_true, Nat.zero_add]
            exact ihx
          · have hd' : decide (x ≠ c) = true := decide_eq_true hxc
            rw [hd']
            simp only [ite_true, total_cons, hxc, ite_false]
            rw [ihx]
      rw [hfilt]
      congr 1
      apply ih l₁' (nodup_filter_list _ h₁) hcs_nodup
      · intro x hx
        rw [List.mem_filter]
        exact ⟨hsub x (List.Mem.tail c hx), decide_eq_true (fun hxc => hc_not (hxc ▸ hx))⟩
      · intro x hx hxnot
        rw [List.mem_filter] at hx
        have hxc : x ≠ c := of_decide_eq_true hx.2
        exact hz x hx.1 (fun hm => by cases hm with | head => exact hxc rfl | tail _ hm' => exact hxnot hm')
  have hG_eq : BipartiteBalance.total G.verts f = BipartiteBalance.total centerList f :=
    hsub_sum G.verts centerList G.nodup hcl_nodup
      (fun x _ => G.complete x)
      (fun x _ hx => hzero x (fun hc => hx ((hmem_cl x).mpr hc)))
  rw [hG_eq]
  simp only [centerList, total_map, compPairs]
  -- Convert filtered sum over `pairs` to conditional sum over `pairs`
  have hfilt_pairs : ∀ (ls : List (Letter L × Letter L)),
      BipartiteBalance.total (ls.filter (fun ab => decide (Comp L ab.1 ab.2))) (fun ab => f (centerVert hL ab.1 ab.2)) =
      BipartiteBalance.total ls (fun ab => if Comp L ab.1 ab.2 then f (centerVert hL ab.1 ab.2) else 0) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons ab rest ih =>
      rw [List.filter_cons, total_cons]
      by_cases hc : Comp L ab.1 ab.2
      · rw [decide_eq_true hc]
        simp only [ite_true, total_cons, hc, ih]
      · rw [decide_eq_false hc]
        simp only [Bool.false_eq_true, ite_false, hc, Nat.zero_add, ih]
  rw [hfilt_pairs pairs]
  simp only [pairs, total_flatMap, total_map]

/-- Exact mass of `X0`: `P0 + 3 * L * B = F^2 + (3 * L - 24 * U) * B - 1`. -/
theorem X0_mass {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      P0Param L + 3 * (L * BParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      FParam L * FParam L + (3 * L - 24 * UParam) * BParam L - 1 := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then P0Param L else 0
  let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
  have hsplit : ∀ p, X0 hL p = origFn p + centFn p := by
    intro p
    simp only [X0, origFn, centFn]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      simp [hnc]
    · simp [ho]
  have hmass1 : mass G (X0 hL) = P0Param L + 3 * (L * BParam L) := by
    unfold mass
    rw [total_congr G.verts (X0 hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p)]
    rw [total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origFn = P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (P0Param L)
    have hc_sum : BipartiteBalance.total G.verts centFn = 3 * (L * BParam L) := by
      rw [total_over_centers hL centFn (fun p hnc => by simp [centFn, hnc])]
      have h3 : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centFn (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centFn, hc, hisc]
        · simp [hc]
      rw [h3]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => 3 * (if Comp L a b then 1 else 0))) =
          3 * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ 3 _
      rw [hscale, total_comp_pairs L]
    rw [ho_sum, hc_sum]
  refine ⟨hmass1, ?_⟩
  rw [hmass1]
  unfold P0Param FParam
  have hFsq : 2 ^ DParam L * 2 ^ DParam L = 2 ^ (2 * DParam L) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul : (3 * L - 24 * UParam) * BParam L = 3 * (L * BParam L) - 24 * UParam * BParam L := by
    rw [Nat.sub_mul, Nat.mul_assoc 3 L (BParam L)]
  have h24_lt : 24 * UParam * BParam L + 3 < 2 ^ (2 * DParam L) := hb.2.2.2.2
  have h24_le_3L : 24 * UParam * BParam L ≤ 3 * (L * BParam L) := by
    have : 24 * UParam ≤ 3 * L := Nat.le_of_lt hb.2.1
    calc 24 * UParam * BParam L ≤ (3 * L) * BParam L := Nat.mul_le_mul_right _ this
      _ = 3 * (L * BParam L) := Nat.mul_assoc 3 L (BParam L)
  rw [hFsq, hmul]
  omega

/-- Initial rank weight of `X0` satisfies `Φ(X0) < 2^(2D) + 2^(2D - 3)`. -/
theorem X0_rankWeight_lt {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    rankWeight (Cart (JGraph L hL) (JGraph L hL)) prodRank (X0 hL) <
      2 ^ (2 * DParam L) + 2 ^ (2 * DParam L - 3) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  let origW : PVert L → Nat := fun p => if p = (p0 L, p0 L) then P0Param L else 0
  let centW : PVert L → Nat := fun p =>
    if @decide (isCenter hL p) (Classical.propDecidable _) then 3 * UParam else 0
  have hsplit : ∀ p, X0 hL p * 2 ^ prodRank p = origW p + centW p := by
    intro p
    simp only [X0, origW, centW]
    by_cases ho : p = (p0 L, p0 L)
    · subst ho
      have hnc := p0_not_center hL
      have hr0 : prodRank (p0 L, p0 L) = 0 := rfl
      simp [hnc, hr0]
    · simp only [ho, ite_false, Nat.zero_add]
      by_cases hc : isCenter hL p
      · rcases hc with ⟨a, b, hcomp, rfl⟩
        have hr16 : 2 ^ prodRank (word8 hL a, word8 hL b) = UParam := by
          have h16 : prodRank (word8 hL a, word8 hL b) = 16 := rfl
          rw [h16]; rfl
        have hisc : isCenter hL (word8 hL a, word8 hL b) := ⟨a, b, hcomp, rfl⟩
        simp [hisc, hr16]
      · simp [hc]
  have hPhi : rankWeight G prodRank (X0 hL) = P0Param L + 3 * (L * BParam L) * UParam := by
    unfold rankWeight
    rw [total_congr G.verts _ (fun p => origW p + centW p) (fun p _ => hsplit p), total_add_fn]
    have ho_sum : BipartiteBalance.total G.verts origW = P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (P0Param L)
    have hc_sum : BipartiteBalance.total G.verts centW = 3 * (L * BParam L) * UParam := by
      rw [total_over_centers hL centW (fun p hnc => by simp [centW, hnc])]
      have h3u : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centW (centerVert hL a b) else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centW, hc, hisc]
        · simp [hc]
      rw [h3u]
      have hscale : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => (3 * UParam) * (if Comp L a b then 1 else 0))) =
          (3 * UParam) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        exact total_scale_left _ (3 * UParam) _
      rw [hscale, total_comp_pairs L]
      calc (3 * UParam) * (L * BParam L)
          = 3 * (UParam * (L * BParam L)) := Nat.mul_assoc _ _ _
        _ = 3 * ((L * BParam L) * UParam) := by rw [Nat.mul_comm UParam _]
        _ = 3 * (L * BParam L) * UParam := (Nat.mul_assoc _ _ _).symm
    rw [ho_sum, hc_sum]
  dsimp only
  rw [hPhi]
  unfold P0Param
  have h1 := hb.2.2.1
  have h2 := hb.2.2.2.1
  have h3 := hb.2.2.2.2
  omega

/-! ## 2. Closed Neighborhoods `N[c]`, Disjointness, Crossing Retention, and Separation -/

/-- Closed neighborhood membership in `J(L) □ J(L)`: `p ∈ N[c]` iff `p = c` or `Cart.adj c p`. -/
def inClosedNbhd {L : Nat} (hL : 4 ≤ L) (c p : PVert L) : Prop :=
  p = c ∨ (Cart (JGraph L hL) (JGraph L hL)).adj c p

/-- Exact letter tag of any vertex in `N[centerVert hL a b]`:
    both coordinates are single-letter word vertices at ranks `7, 8, 9` carrying `a` and `b`! -/
theorem inClosedNbhd_center_coords {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p) :
    (p.1 = word7 hL a ∨ p.1 = word8 hL a ∨ p.1 = word9 hL a) ∧
    (p.2 = word7 hL b ∨ p.2 = word8 hL b ∨ p.2 = word9 hL b) := by
  rcases hp with rfl | hadj
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · change JAdj L (word8 hL b) p.2 at h2
      rw [rank8_adj_iff hL b p.2] at h2
      rcases h2 with h7 | h9
      · exact ⟨Or.inr (Or.inl h1.symm), Or.inl h7⟩
      · exact ⟨Or.inr (Or.inl h1.symm), Or.inr (Or.inr h9)⟩
    · change JAdj L (word8 hL a) p.1 at h1
      rw [rank8_adj_iff hL a p.1] at h1
      rcases h1 with h7 | h9
      · exact ⟨Or.inl h7, Or.inr (Or.inl h2.symm)⟩
      · exact ⟨Or.inr (Or.inr h9), Or.inr (Or.inl h2.symm)⟩

theorem single789_letter_inj {L : Nat} (hL : 4 ≤ L) {a₁ a₂ : Letter L} {v : JVert L}
    (h1 : v = word7 hL a₁ ∨ v = word8 hL a₁ ∨ v = word9 hL a₁)
    (h2 : v = word7 hL a₂ ∨ v = word8 hL a₂ ∨ v = word9 hL a₂) : a₁ = a₂ := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with heq | heq | heq <;>
    (simp only [word7, word8, word9] at heq; cases heq; try rfl)

/-- Closed-neighborhood disjointness: distinct centers have disjoint `N[c]`. -/
theorem closedNbhd_disjoint {L : Nat} (hL : 4 ≤ L) {a₁ b₁ a₂ b₂ : Letter L} {p : PVert L}
    (h1 : inClosedNbhd hL (centerVert hL a₁ b₁) p)
    (h2 : inClosedNbhd hL (centerVert hL a₂ b₂) p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ⟨c11, c12⟩ := inClosedNbhd_center_coords hL h1
  have ⟨c21, c22⟩ := inClosedNbhd_center_coords hL h2
  exact ⟨single789_letter_inj hL c11 c21, single789_letter_inj hL c12 c22⟩

/-- No two centers are adjacent (both have rank 16, bipartite!). -/
theorem center_not_adj_center {L : Nat} (hL : 4 ≤ L) {a₁ b₁ a₂ b₂ : Letter L} :
    ¬ (Cart (JGraph L hL) (JGraph L hL)).adj (centerVert hL a₁ b₁) (centerVert hL a₂ b₂) := by
  intro hadj
  rcases prodRank_valid hL _ _ hadj with hu | hd
  · simp only [centerVert_rank] at hu; omega
  · simp only [centerVert_rank] at hd; omega

/-- Any vertex `p ∈ N[c]` has `prodRank p ∈ {15, 16, 17}`, so is neither `(p0, p0)` nor `(pD, pD)`. -/
theorem inClosedNbhd_rank_bounds {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p) :
    15 ≤ prodRank p ∧ prodRank p ≤ 17 := by
  rcases hp with rfl | hadj
  · simp [centerVert_rank]
  · rcases prodRank_valid hL _ _ hadj with hu | hd
    · simp only [centerVert_rank] at hu; omega
    · simp only [centerVert_rank] at hd; omega

/-- Strictly increasing path in `Cart (JGraph L hL) (JGraph L hL)`. -/
inductive ProdUpPath {L : Nat} (hL : 4 ≤ L) : PVert L → PVert L → Prop where
  | refl (p : PVert L) : ProdUpPath hL p p
  | step {p q r : PVert L} :
      (Cart (JGraph L hL) (JGraph L hL)).adj p q →
      prodRank q = prodRank p + 1 →
      ProdUpPath hL q r →
      ProdUpPath hL p r

theorem ProdUpPath.proj {L : Nat} (hL : 4 ≤ L) {p q : PVert L} (h : ProdUpPath hL p q) :
    JUpPath L p.1 q.1 ∧ JUpPath L p.2 q.2 := by
  induction h with
  | refl x => exact ⟨JUpPath.refl x.1, JUpPath.refl x.2⟩
  | @step u v w hadj hinc _ ih =>
    rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases h2 with hup | hdn
      · exact ⟨h1 ▸ ih.1, JUpPath.step hup ih.2⟩
      · have hr := JUp.rank_succ (hL := hL) hdn
        unfold prodRank at hinc; rw [h1] at hinc; omega
    · rcases h1 with hup | hdn
      · exact ⟨JUpPath.step hup ih.1, h2 ▸ ih.2⟩
      · have hr := JUp.rank_succ (hL := hL) hdn
        unfold prodRank at hinc; rw [h2] at hinc; omega

/-- Crossing retention predicate for a single crossing source `s = (u₁, u₂)` with `prodRank s = 2D - 4`:
    pick coordinate 1 if `u₁.rank ≤ D - 2`, else coordinate 2 (which then has `u₂.rank ≤ D - 2`). -/
def matchesCrossing {L : Nat} (s : PVert L) (a b : Letter L) : Prop :=
  if s.1.rank ≤ DParam L - 2 then
    match s.1 with
    | .spine _ _ => False
    | .word _ _ _ w _ => a ∈ w.letters
  else
    match s.2 with
    | .spine _ _ => False
    | .word _ _ _ w _ => b ∈ w.letters

/-- Each crossing source matches at most `B` complementary pairs `(a, b)`. -/
theorem matchesCrossing_count_le {L : Nat} (s : PVert L) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    BParam L := by
  by_cases h1 : s.1.rank ≤ DParam L - 2
  · cases hs1 : s.1 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesCrossing s a b := by
          unfold matchesCrossing; simp only [h1, ite_true]; rw [hs1]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ a ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesCrossing s a b ↔ a ∈ w.letters := by
          unfold matchesCrossing; simp only [h1, ite_true]; rw [hs1]
        by_cases hc : Comp L a b <;> by_cases ha : a ∈ w.letters <;> simp [hc, ha, hiff]
      rw [heq]; exact word_comp_first_le w
  · cases hs2 : s.2 with
    | spine j hj =>
      have hz : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
        apply total_eq_zero_of_all_zero; intro a _
        apply total_eq_zero_of_all_zero; intro b _
        have hnm : ¬ matchesCrossing s a b := by
          unfold matchesCrossing; simp only [h1, ite_false]; rw [hs2]; exact id
        simp [hnm]
      rw [hz]; exact Nat.zero_le _
    | word j hj7 hjD w hlen =>
      have heq : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) =
          BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b ∧ b ∈ w.letters then 1 else 0)) := by
        apply total_congr; intro a _; apply total_congr; intro b _
        have hiff : matchesCrossing s a b ↔ b ∈ w.letters := by
          unfold matchesCrossing; simp only [h1, ite_false]; rw [hs2]
        by_cases hc : Comp L a b <;> by_cases hb : b ∈ w.letters <;> simp [hc, hb, hiff]
      rw [heq]; exact word_comp_second_le w

/-- Union bound: any list `cs` of crossing sources retains at most `cs.length * B` centers. -/
theorem retained_count_le {L : Nat} (cs : List (PVert L)) :
    BipartiteBalance.total (allLetters L) (fun a =>
      BipartiteBalance.total (allLetters L) (fun b =>
        if Comp L a b ∧ @decide (∃ s ∈ cs, matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) ≤
    cs.length * BParam L := by
  induction cs with
  | nil =>
    have hz : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ s ∈ ([] : List (PVert L)), matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) = 0 := by
      apply total_eq_zero_of_all_zero; intro a _
      apply total_eq_zero_of_all_zero; intro b _; simp
    rw [hz]; exact Nat.zero_le _
  | cons s rest ih =>
    have hle : BipartiteBalance.total (allLetters L) (fun a =>
        BipartiteBalance.total (allLetters L) (fun b =>
          if Comp L a b ∧ @decide (∃ x ∈ s :: rest, matchesCrossing x a b) (Classical.propDecidable _) then 1 else 0)) ≤
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (matchesCrossing s a b) (Classical.propDecidable _) then 1 else 0)) +
        BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b =>
            if Comp L a b ∧ @decide (∃ x ∈ rest, matchesCrossing x a b) (Classical.propDecidable _) then 1 else 0)) := by
      rw [← total_add_fn]
      apply total_le_total; intro a _
      rw [← total_add_fn]
      apply total_le_total; intro b _
      by_cases hc : Comp L a b
      · by_cases hms : matchesCrossing s a b
        · simp [hc, hms]
        · by_cases hmr : ∃ x ∈ rest, matchesCrossing x a b
          · simp [hc, hms, hmr]
          · simp [hc, hms, hmr]
      · simp [hc]
    have h1 := matchesCrossing_count_le s
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Separation: if `p ∈ N[centerVert a b]` and there is an increasing path `ProdUpPath p s`
    to a crossing source `s` of rank `2D - 4`, then `matchesCrossing s a b` holds! -/
theorem separation_of_prodUpPath {L : Nat} (hL : 4 ≤ L) {a b : Letter L} {p s : PVert L}
    (hp : inClosedNbhd hL (centerVert hL a b) p)
    (hs : prodRank s = 2 * DParam L - 4)
    (hpath : ProdUpPath hL p s) :
    matchesCrossing s a b := by
  have ⟨hc1, hc2⟩ := inClosedNbhd_center_coords hL hp
  have ⟨hp1, hp2⟩ := hpath.proj hL
  have hs1_le : s.1.rank ≤ DParam L := by
    cases s.1 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hs2_le : s.2.rank ≤ DParam L := by
    cases s.2 with
    | spine j hj => exact hj
    | word j _ hjD _ _ => simp only [JVert.rank]; omega
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  unfold matchesCrossing
  by_cases h1 : s.1.rank ≤ DParam L - 2
  · simp only [h1, ite_true]
    have hpersist : ∃ j hj7 hjD w hlen, s.1 = JVert.word j hj7 hjD w hlen ∧ a ∈ w.letters := by
      rcases hc1 with heq | heq | heq
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
      · rcases letter_persistence hL hp1 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs1, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs1, hsub a (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs1, hamem⟩
    rw [hs1]; exact hamem
  · simp only [h1, ite_false]
    have h2 : s.2.rank ≤ DParam L - 2 := by
      unfold prodRank at hs; omega
    have hpersist : ∃ j hj7 hjD w hlen, s.2 = JVert.word j hj7 hjD w hlen ∧ b ∈ w.letters := by
      rcases hc2 with heq | heq | heq
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
      · rcases letter_persistence hL hp2 heq (by omega) with ⟨j, hj7, hjD, w, hlen, hs2, hsub⟩
        exact ⟨j, hj7, hjD, w, hlen, hs2, hsub b (by simp [singleWord])⟩
    rcases hpersist with ⟨j, hj7, hjD, w, hlen, hs2, hbmem⟩
    rw [hs2]; exact hbmem

/-! ## 3. Nonempty Positive Remaining Increasing Paths & Main Product Unreachability Theorem -/

/-- Nonempty strictly rank-increasing path of positive non-dormant arcs. -/
inductive IncPosPath {V : Type} (G : Graph V) (rank : V → Nat)
    (y : V → V → Nat) (k : V → BipartiteBalance.Kind) : V → V → Prop where
  | single {u v : V} : k u ≠ .dormant → 0 < y u v → rank v = rank u + 1 →
      IncPosPath G rank y k u v
  | step {u v w : V} : k u ≠ .dormant → 0 < y u v → rank v = rank u + 1 →
      IncPosPath G rank y k v w → IncPosPath G rank y k u w

theorem IncPosPath.rank_lt {V : Type} {G : Graph V} {rank : V → Nat}
    {y : V → V → Nat} {k : V → BipartiteBalance.Kind} {u v : V}
    (h : IncPosPath G rank y k u v) : rank u < rank v := by
  induction h with
  | single _ _ hr => omega
  | step _ _ hr _ ih => omega

theorem IncPosPath.append_single {V : Type} {G : Graph V} {rank : V → Nat}
    {y : V → V → Nat} {k : V → BipartiteBalance.Kind} {u v w : V}
    (h1 : IncPosPath G rank y k u v) (hk : k v ≠ .dormant) (hy : 0 < y v w) (hr : rank w = rank v + 1) :
    IncPosPath G rank y k u w := by
  induction h1 with
  | single hku hyu hru => exact IncPosPath.step hku hyu hru (IncPosPath.single hk hy hr)
  | step hku hyu hru _ ih => exact IncPosPath.step hku hyu hru (ih hk hy hr)

theorem IncPosPath.toProdUpPath {L : Nat} (hL : 4 ≤ L) {y : PVert L → PVert L → Nat}
    (hsupp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    {k : PVert L → BipartiteBalance.Kind} {u v : PVert L}
    (h : IncPosPath (Cart (JGraph L hL) (JGraph L hL)) prodRank y k u v) :
    ProdUpPath hL u v := by
  induction h with
  | single _ hy hr => exact ProdUpPath.step (hsupp _ _ hy) hr (ProdUpPath.refl _)
  | step _ hy hr _ ih => exact ProdUpPath.step (hsupp _ _ hy) hr ih

/-- Any `IncPosPath` crossing from `rank u ≤ r` to `r + 1 ≤ rank w` uses a crossing arc `s -> s'`
    with `rank s = r`, `rank s' = r + 1`, `0 < y s s'`, and `ProdUpPath u s`. -/
theorem IncPosPath.crossing_cut {L : Nat} (hL : 4 ≤ L) {y : PVert L → PVert L → Nat}
    (hsupp : ∀ u v, 0 < y u v → (Cart (JGraph L hL) (JGraph L hL)).adj u v)
    {k : PVert L → BipartiteBalance.Kind} {u w : PVert L} {r : Nat}
    (h : IncPosPath (Cart (JGraph L hL) (JGraph L hL)) prodRank y k u w)
    (hu : prodRank u ≤ r) (hw : r + 1 ≤ prodRank w) :
    ∃ s s', prodRank s = r ∧ prodRank s' = r + 1 ∧ 0 < y s s' ∧ ProdUpPath hL u s := by
  induction h with
  | @single a b _ hy hr =>
    have ha : prodRank a = r := by omega
    have hb : prodRank b = r + 1 := by omega
    exact ⟨a, b, ha, hb, hy, ProdUpPath.refl a⟩
  | @step a b c _ hy hr _ ih =>
    by_cases hbr : prodRank b ≤ r
    · rcases ih hbr hw with ⟨s, s', hs, hs', hys, hps⟩
      exact ⟨s, s', hs, hs', hys, ProdUpPath.step (hsupp a b hy) hr hps⟩
    · have ha : prodRank a = r := by omega
      have hb : prodRank b = r + 1 := by omega
      exact ⟨a, b, ha, hb, hy, ProdUpPath.refl a⟩

/-- Main Product Unreachability Theorem:
    For EVERY `L ≥ 2^21`, the explicit board `X0` on `J(L) □ J(L)` fails to solve `(pD, pD)`. -/
theorem X0_not_solves {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  have hD := DParam_ge hL
  have hh := hParam_ge hL
  let G := Cart (JGraph L hL) (JGraph L hL)
  let t : PVert L := (pD L, pD L)
  let d : Nat := 2 * DParam L
  let g : PVert L → Nat := fun i => if i = t then 1 else 0
  dsimp only
  rintro ⟨X_end, hreach, ht⟩
  -- 1. Extract exact edge-supported arc counts `y` and `hbalance`
  rcases hbalance_of_reach hreach ht with ⟨y, hsupp, hcons, hbal⟩
  -- 2. Weight bounds & crossing count ≤ 8 via `BipartiteBalance.crossing_count`
  have hPhiX : rankWeight G prodRank (X0 hL) < 2 ^ d + 2 ^ (d - 3) := X0_rankWeight_lt hL21
  have ht_rank : prodRank t = d := by
    change DParam L + DParam L = 2 * DParam L; omega
  have hEnd : 2 ^ d ≤ rankWeight G prodRank X_end := by
    have h1 : X_end t * 2 ^ prodRank t ≤ rankWeight G prodRank X_end :=
      single_le_total (G.complete t) (fun v => X_end v * 2 ^ prodRank v)
    rw [ht_rank] at h1
    have h2 : 1 * 2 ^ d ≤ X_end t * 2 ^ d := Nat.mul_le_mul_right _ ht
    omega
  have hXhigh : ∀ v, d - 3 ≤ prodRank v → X0 hL v = 0 := by
    intro v hrv
    apply X0_zero_of_other hL
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hrv; omega
    · rintro ⟨a, b, _, rfl⟩; simp [prodRank, word8, JVert.rank] at hrv; omega
  have hcross8 : crossTotal G prodRank d y ≤ 8 :=
    crossTotal_le_eight (prodRank_valid hL) (by omega) hsupp hcons hPhiX hEnd hXhigh
  let cs := crossingSources G prodRank d y
  have hcs_len : cs.length ≤ 8 :=
    Nat.le_trans (crossingSources_length_le_crossTotal G prodRank d y) hcross8
  -- 3. Retained vs unretained complementary centers
  let isRetained : Letter L → Letter L → Prop := fun a b => ∃ s ∈ cs, matchesCrossing s a b
  let isUnretCenter : PVert L → Prop := fun c =>
    ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ c = centerVert hL a b
  let isDormant : PVert L → Prop := fun c => isUnretCenter c ∧ BipartiteBalance.arrivals G.verts y c = 0
  let isActive : PVert L → Prop := fun c => isUnretCenter c ∧ 1 ≤ BipartiteBalance.arrivals G.verts y c
  let isReceiver : PVert L → Prop := fun v => ∃ c, isDormant c ∧ 0 < y c v
  -- Dormant center has out-degree ≤ 1 (by integrality `2 * out ≤ 3`), hence at most one outgoing arc of value 1!
  have hdorm_out_le : ∀ c, isDormant c → BipartiteBalance.total G.verts (y c) ≤ 1 := by
    intro c ⟨⟨a, b, hcomp, _, hc_eq⟩, harr0⟩
    subst hc_eq
    have hb_c := hbal (centerVert hL a b)
    have hXc : X0 hL (centerVert hL a b) = 3 := X0_at_center hL hcomp
    have hne_t : centerVert hL a b ≠ (pD L, pD L) := by
      intro heq; have hr := congrArg prodRank heq
      rw [centerVert_rank, ht_rank] at hr; omega
    change 2 * BipartiteBalance.total G.verts (y (centerVert hL a b)) +
           (if centerVert hL a b = (pD L, pD L) then 1 else 0) ≤
           X0 hL (centerVert hL a b) + BipartiteBalance.arrivals G.verts y (centerVert hL a b) at hb_c
    rw [hXc, harr0] at hb_c
    simp only [hne_t, ite_false] at hb_c
    omega
  have hdorm_arc_eq_one : ∀ c v, isDormant c → 0 < y c v → y c v = 1 := by
    intro c v hd hy
    have hle := single_le_total (G.complete v) (y c)
    have hout := hdorm_out_le c hd
    omega
  -- Unique dormant source for any receiver (by `N[c]`-disjointness!)
  have hdorm_unique : ∀ c₁ c₂ v, isDormant c₁ → isDormant c₂ → 0 < y c₁ v → 0 < y c₂ v → c₁ = c₂ := by
    intro c₁ c₂ v ⟨⟨a₁, b₁, _, _, hc1⟩, _⟩ ⟨⟨a₂, b₂, _, _, hc2⟩, _⟩ hy1 hy2
    subst hc1; subst hc2
    have hnb1 : inClosedNbhd hL (centerVert hL a₁ b₁) v := Or.inr (hsupp _ _ hy1)
    have hnb2 : inClosedNbhd hL (centerVert hL a₂ b₂) v := Or.inr (hsupp _ _ hy2)
    have ⟨ha, hb⟩ := closedNbhd_disjoint hL hnb1 hnb2
    subst ha; subst hb; rfl
  -- Receiver is never a center, never `(p0, p0)`, and never `t`!
  have hrec_props : ∀ v, isReceiver v → ¬ isCenter hL v ∧ v ≠ (p0 L, p0 L) ∧ v ≠ t := by
    intro v ⟨c, ⟨⟨a, b, _, _, hc_eq⟩, _⟩, hy⟩
    subst hc_eq
    have hadj := hsupp _ _ hy
    have hnb : inClosedNbhd hL (centerVert hL a b) v := Or.inr hadj
    have hr := inClosedNbhd_rank_bounds hL hnb
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a', b', _, rfl⟩
      exact center_not_adj_center hL hadj
    · intro ho; subst ho; simp [prodRank, p0, JVert.rank] at hr
    · intro hteq; subst hteq; rw [ht_rank] at hr; omega
  -- 4. Define `Kind` assignment `k : PVert L → BipartiteBalance.Kind`
  let k : PVert L → BipartiteBalance.Kind := fun v =>
    if @decide (isActive v) (Classical.propDecidable _) then .active
    else if @decide (isDormant v) (Classical.propDecidable _) then .dormant
    else if @decide (isReceiver v) (Classical.propDecidable _) then .receiver
    else .plain
  have hk_active : ∀ v, k v = .active ↔ isActive v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · simp [ha]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_dormant : ∀ v, k v = .dormant ↔ isDormant v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnd : ¬ isDormant v := fun hd => by have := ha.2; have := hd.2; omega
      simp [ha, hnd]
    · by_cases hd : isDormant v
      · simp [ha, hd]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  have hk_receiver : ∀ v, k v = .receiver ↔ isReceiver v := by
    intro v; simp only [k]
    by_cases ha : isActive v
    · have hnr : ¬ isReceiver v := fun hr =>
        (hrec_props v hr).1 (by rcases ha.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
      simp [ha, hnr]
    · by_cases hd : isDormant v
      · have hnr : ¬ isReceiver v := fun hr =>
          (hrec_props v hr).1 (by rcases hd.1 with ⟨a, b, hc, _, rfl⟩; exact ⟨a, b, hc, rfl⟩)
        simp [ha, hd, hnr]
      · by_cases hr : isReceiver v <;> simp [ha, hd, hr]
  -- Every site in `E = {v : k v = .active ∨ k v = .receiver}` belongs to `N[c]` of a UNIQUE unretained center `c`,
  -- and at most ONE site per `N[c]` belongs to `E`!
  have hE_in_unret : ∀ v, (k v ≠ .plain ∧ k v ≠ .dormant) →
      ∃ a b, Comp L a b ∧ ¬ isRetained a b ∧ inClosedNbhd hL (centerVert hL a b) v := by
    intro v ⟨hnp, hnd⟩
    cases hkv : k v with
    | plain => exact absurd hkv hnp
    | dormant => exact absurd hkv hnd
    | active =>
      have ha := (hk_active v).mp hkv
      rcases ha.1 with ⟨a, b, hcomp, hnret, rfl⟩
      exact ⟨a, b, hcomp, hnret, Or.inl rfl⟩
    | receiver =>
      have hr := (hk_receiver v).mp hkv
      rcases hr with ⟨c, ⟨⟨a, b, hcomp, hnret, rfl⟩, _⟩, hy⟩
      exact ⟨a, b, hcomp, hnret, Or.inr (hsupp _ _ hy)⟩
  have hE_unique_in_nbhd : ∀ {a b : Letter L} {u v : PVert L},
      (k u ≠ .plain ∧ k u ≠ .dormant) → (k v ≠ .plain ∧ k v ≠ .dormant) →
      inClosedNbhd hL (centerVert hL a b) u → inClosedNbhd hL (centerVert hL a b) v →
      u = v := by
    intro a b u v ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    cases hku : k u with
    | plain => exact absurd hku hup
    | dormant => exact absurd hku hud
    | active =>
      have hau := (hk_active u).mp hku
      rcases hau.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea, eb⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnu
      subst ea; subst eb
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2; rfl
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c, hd_c, hy_c⟩
        rcases hd_c.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy_c)) hnv
        subst ea2; subst eb2
        have := hau.2; have := hd_c.2; omega
    | receiver =>
      have hru := (hk_receiver u).mp hku
      rcases hru with ⟨c₁, hd1, hy1⟩
      rcases hd1.1 with ⟨a₁, b₁, _, _, rfl⟩
      have ⟨ea1, eb1⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy1)) hnu
      subst ea1; subst eb1
      cases hkv : k v with
      | plain => exact absurd hkv hvp
      | dormant => exact absurd hkv hvd
      | active =>
        have hav := (hk_active v).mp hkv
        rcases hav.1 with ⟨a₂, b₂, _, _, rfl⟩
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inl rfl) hnv
        subst ea2; subst eb2
        have := hav.2; have := hd1.2; omega
      | receiver =>
        have hrv := (hk_receiver v).mp hkv
        rcases hrv with ⟨c₂, hd2, hy2⟩
        rcases hd2.1 with ⟨a₂, b₂, _, _, hc2⟩
        subst hc2
        have ⟨ea2, eb2⟩ := closedNbhd_disjoint hL (Or.inr (hsupp _ _ hy2)) hnv
        rcases ea2 with rfl; rcases eb2 with rfl
        -- Both `u` and `v` have positive arcs from the SAME dormant center `centerVert a₂ b₂`!
        apply Classical.byContradiction
        intro huv
        have hsum : y (centerVert hL a₂ b₂) u + y (centerVert hL a₂ b₂) v ≤
            BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
          have h1 : BipartiteBalance.total G.verts (fun w => if w = u then y (centerVert hL a₂ b₂) u else 0) +
                    BipartiteBalance.total G.verts (fun w => if w = v then y (centerVert hL a₂ b₂) v else 0) ≤
                    BipartiteBalance.total G.verts (y (centerVert hL a₂ b₂)) := by
            rw [← total_add_fn]
            apply total_le_total; intro w _
            by_cases hwu : w = u
            · subst hwu; simp [huv]
            · by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · simp [hwu, hwv]
          rw [total_ite_eq G.nodup (G.complete u), total_ite_eq G.nodup (G.complete v)] at h1
          exact h1
        have hout := hdorm_out_le _ hd1
        omega
  -- 5. Exact relation between `arrivals` and `usable`:
  --    `arrivals i = usable i + (if isReceiver i then 1 else 0)`!
  have harr_usable : ∀ i,
      BipartiteBalance.arrivals G.verts y i =
      BipartiteBalance.usable G.verts y k i + (if @decide (isReceiver i) (Classical.propDecidable _) then 1 else 0) := by
    intro i
    have hdiff : BipartiteBalance.arrivals G.verts y i =
        BipartiteBalance.usable G.verts y k i +
        BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) := by
      unfold BipartiteBalance.arrivals BipartiteBalance.usable
      rw [← total_add_fn]
      apply total_congr; intro j _
      cases hkj : k j <;> simp [BipartiteBalance.incoming]
    rw [hdiff]
    congr 1
    by_cases hri : isReceiver i
    · simp only [hri, decide_true, ite_true]
      rcases hri with ⟨c, hdc, hyci⟩
      have h1 : BipartiteBalance.total G.verts (fun j => if k j = .dormant then y j i else 0) =
                BipartiteBalance.total G.verts (fun j => if j = c then 1 else 0) := by
        apply total_congr; intro j _
        by_cases hjc : j = c
        · subst hjc
          have hkc : k j = .dormant := (hk_dormant j).mpr hdc
          simp [hkc, hdorm_arc_eq_one j i hdc hyci]
        · by_cases hkj : k j = .dormant
          · have hdj := (hk_dormant j).mp hkj
            have hy0 : y j i = 0 := by
              apply Classical.byContradiction; intro hne
              exact hjc (hdorm_unique j c i hdj hdc (by omega) hyci)
            simp [hjc, hkj, hy0]
          · simp [hjc, hkj]
      rw [h1, total_ite_eq G.nodup (G.complete c) 1]
    · simp only [hri, decide_false, Bool.false_eq_true, ite_false]
      apply total_eq_zero_of_all_zero; intro j _
      by_cases hkj : k j = .dormant
      · have hdj := (hk_dormant j).mp hkj
        have hy0 : y j i = 0 := by
          apply Classical.byContradiction; intro hne
          exact hri ⟨j, hdj, by omega⟩
        simp [hkj, hy0]
      · simp [hkj]
  -- 6. Prove `hclass : ∀ i, BipartiteBalance.Local (k i) (X0 i) (g i) (arrivals y i) (usable y k i)`!
  have hclass : ∀ i, BipartiteBalance.Local (k i) (X0 hL i) (g i)
      (BipartiteBalance.arrivals G.verts y i) (BipartiteBalance.usable G.verts y k i) := by
    intro i
    have hau := harr_usable i
    cases hki : k i with
    | plain =>
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      exact hau
    | active =>
      have hai := (hk_active i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hai.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      exact ⟨X0_at_center hL hcomp, by simp [g, hne_t], hai.2, hau⟩
    | dormant =>
      have hdi := (hk_dormant i).mp hki
      have hnr : ¬ isReceiver i := fun hr => by
        have := (hk_receiver i).mpr hr; rw [hki] at this; cases this
      simp only [hnr, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hau
      rcases hdi.1 with ⟨a, b, hcomp, _, hi_eq⟩
      subst hi_eq
      have hne_t : centerVert hL a b ≠ t := by
        intro heq; have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
      have ha0 : BipartiteBalance.arrivals G.verts y (centerVert hL a b) = 0 := hdi.2
      have hb0 : BipartiteBalance.usable G.verts y k (centerVert hL a b) = 0 := by rw [← hau, ha0]
      exact ⟨X0_at_center hL hcomp, by simp [g, hne_t], ha0, hb0⟩
    | receiver =>
      have hri := (hk_receiver i).mp hki
      simp only [hri, decide_true, ite_true] at hau
      have ⟨hnc, hno, hnt⟩ := hrec_props i hri
      exact ⟨X0_zero_of_other hL hno hnc, by simp [g, hnt], hau⟩
  -- 7. Discounted set `S`: reachable from `E` by nonempty positive non-dormant increasing path
  let S : PVert L → Prop := fun v =>
    ∃ u, k u ≠ .plain ∧ k u ≠ .dormant ∧ IncPosPath G prodRank y k u v
  -- `S ∩ E = ∅`: no increasing path between two sites in `E`!
  have hS_disj_E : ∀ v, k v ≠ .plain → k v ≠ .dormant → ¬ S v := by
    intro v hvp hvd ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a₁, b₁, _, _, hnu⟩
    rcases hE_in_unret v ⟨hvp, hvd⟩ with ⟨a₂, b₂, _, _, hnv⟩
    have hlt := hpath.rank_lt
    have ⟨hp1, hp2⟩ := (hpath.toProdUpPath hL hsupp).proj hL
    have ⟨cu1, cu2⟩ := inClosedNbhd_center_coords hL hnu
    have ⟨cv1, cv2⟩ := inClosedNbhd_center_coords hL hnv
    -- By letter persistence in both coordinates (since ranks of v are ≤ 9 < D), a₁ = a₂ and b₁ = b₂!
    have hpers : ∀ {x y : JVert L} {l₁ l₂ : Letter L},
        JUpPath L x y →
        (x = word7 hL l₁ ∨ x = word8 hL l₁ ∨ x = word9 hL l₁) →
        (y = word7 hL l₂ ∨ y = word8 hL l₂ ∨ y = word9 hL l₂) → l₁ = l₂ := by
      intro x y l₁ l₂ hxy hx hy
      have hy_lt : y.rank < DParam L := by
        rcases hy with rfl | rfl | rfl <;> (simp only [word7, word8, word9, JVert.rank]; omega)
      have hsub : ∃ j hj7 hjD w hlen, y = JVert.word j hj7 hjD w hlen ∧ l₁ ∈ w.letters := by
        rcases hx with rfl | rfl | rfl <;>
        · rcases letter_persistence hL hxy rfl hy_lt with ⟨j, hj7, hjD, w, hlen, hyw, hs⟩
          exact ⟨j, hj7, hjD, w, hlen, hyw, hs l₁ (by simp [singleWord])⟩
      rcases hsub with ⟨j, hj7, hjD, w, hlen, hyw, hl1⟩
      rcases hy with rfl | rfl | rfl <;>
      · cases hyw; simp only [singleWord, List.mem_singleton] at hl1; exact hl1
    have ha : a₁ = a₂ := hpers hp1 cu1 cv1
    have hb : b₁ = b₂ := hpers hp2 cu2 cv2
    subst ha; subst hb
    have huv := hE_unique_in_nbhd ⟨hup, hud⟩ ⟨hvp, hvd⟩ hnu hnv
    subst huv
    exact Nat.lt_irrefl _ hlt
  -- `t ∉ S` (by crossing cut + separation!)
  have ht_not_S : ¬ S t := by
    rintro ⟨u, hup, hud, hpath⟩
    rcases hE_in_unret u ⟨hup, hud⟩ with ⟨a, b, _, hnret, hnu⟩
    have hru := inClosedNbhd_rank_bounds hL hnu
    have hru_le : prodRank u ≤ d - 4 := by omega
    have hrt_ge : (d - 4) + 1 ≤ prodRank t := by rw [ht_rank]; omega
    rcases hpath.crossing_cut hL hsupp hru_le hrt_ge with ⟨s, s', hs, hs', hys, hpus⟩
    have hs_mem : s ∈ cs :=
      mem_crossingSources_of_arc G prodRank d y hs (by omega) hys
    have hmatch : matchesCrossing s a b := separation_of_prodUpPath hL hnu hs hpus
    exact hnret ⟨s, hs_mem, hmatch⟩
  -- Define dual weights `z i = BipartiteBalance.scaled (2 ^ prodRank i) (decide (S i))`
  let disc : PVert L → Bool := fun i => @decide (S i) (Classical.propDecidable _)
  let z : PVert L → Nat := fun i => BipartiteBalance.scaled (2 ^ prodRank i) (disc i)
  -- 8. Prove `hedge` by directly instantiating `BipartiteBalance.arc_rate`!
  have hedge : ∀ i j, 0 < y i j → k i ≠ .dormant →
      2 * z j ≤ BipartiteBalance.rate (k i) (z i) := by
    intro i j hypos hki_nd
    have hplain_disc : k i ≠ .plain → disc i = false := by
      intro hnp
      have hns : ¬ S i := hS_disj_E i hnp hki_nd
      simp [disc, hns]
    have hstep : (2 ^ prodRank j = 2 * 2 ^ prodRank i ∧
                  ((disc i = true ∨ k i ≠ .plain) → disc j = true)) ∨
                 2 ^ prodRank i = 2 * 2 ^ prodRank j := by
      rcases prodRank_valid hL i j (hsupp i j hypos) with hup | hdn
      · left
        refine ⟨by rw [hup, Nat.pow_succ, Nat.mul_comm], ?_⟩
        intro hcond
        have hSj : S j := by
          rcases hcond with hdi | hnp
          · have hSi : S i := @of_decide_eq_true (S i) (Classical.propDecidable _) hdi
            rcases hSi with ⟨u, hup', hud', hpu⟩
            exact ⟨u, hup', hud', hpu.append_single hki_nd hypos hup⟩
          · exact ⟨i, hnp, hki_nd, IncPosPath.single hki_nd hypos hup⟩
        simp [disc, hSj]
      · right
        rw [hdn, Nat.pow_succ, Nat.mul_comm]
    exact BipartiteBalance.arc_rate (k i) (2 ^ prodRank i) (2 ^ prodRank j) (disc i) (disc j)
      hki_nd hplain_disc hstep
  -- 9. Invoke `BipartiteBalance.balance_certificate`!
  have hcert : BipartiteBalance.total G.verts (fun i => z i * g i) ≤
               BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) :=
    BipartiteBalance.balance_certificate G.verts y k (X0 hL) g z hbal hclass hedge
  -- 10. Evaluate LHS = 4 * 2^d
  have hkt_plain : k t = .plain := by
    have h1 : ¬ isActive t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h2 : ¬ isDormant t := by
      rintro ⟨⟨a, b, _, _, heq⟩, _⟩
      have hr := congrArg prodRank heq; rw [centerVert_rank, ht_rank] at hr; omega
    have h3 : ¬ isReceiver t := fun hr => (hrec_props t hr).2.2 rfl
    simp [k, h1, h2, h3]
  have hzt : z t = 4 * 2 ^ d := by
    have hd : disc t = false := by simp [disc, ht_not_S]
    simp only [z, hd, BipartiteBalance.scaled, ht_rank, Bool.false_eq_true, ite_false]
  have hlhs : BipartiteBalance.total G.verts (fun i => z i * g i) = 4 * 2 ^ d := by
    have hcon : BipartiteBalance.total G.verts (fun i => z i * g i) =
                BipartiteBalance.total G.verts (fun i => if i = t then 4 * 2 ^ d else 0) := by
      apply total_congr; intro i _
      by_cases hit : i = t
      · subst hit; simp [g, hzt]
      · simp [g, hit]
    rw [hcon, total_ite_eq G.nodup (G.complete t)]
  -- 11. Bound RHS ≤ 4 * (P0 + 3 * U * (8 * B))
  have hrhs : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) ≤
              4 * (P0Param L + 3 * UParam * (8 * BParam L)) := by
    have hz_le4 : ∀ i, z i ≤ 4 * 2 ^ prodRank i := by
      intro i; simp only [z]; cases disc i <;> simp [BipartiteBalance.scaled]
    let origTerm : PVert L → Nat := fun i => if i = (p0 L, p0 L) then 4 * P0Param L else 0
    let retTerm : PVert L → Nat := fun i =>
      if @decide (∃ a b, Comp L a b ∧ isRetained a b ∧ i = centerVert hL a b) (Classical.propDecidable _)
      then 4 * (3 * UParam) else 0
    have hpoint : ∀ i, z i * BipartiteBalance.credit (k i) (X0 hL i) ≤ origTerm i + retTerm i := by
      intro i
      by_cases ho : i = (p0 L, p0 L)
      · subst ho
        have h1 : z (p0 L, p0 L) ≤ 4 := by
          have := hz_le4 (p0 L, p0 L); simp [prodRank, p0, JVert.rank] at this; exact this
        have h2 : BipartiteBalance.credit (k (p0 L, p0 L)) (X0 hL (p0 L, p0 L)) ≤ P0Param L := by
          rw [X0_at_origin]; cases k (p0 L, p0 L) <;> simp [BipartiteBalance.credit]
        have hmul : z (p0 L, p0 L) * BipartiteBalance.credit (k (p0 L, p0 L)) (X0 hL (p0 L, p0 L)) ≤ 4 * P0Param L :=
          Nat.mul_le_mul h1 h2
        simp only [origTerm, ite_true]; omega
      · by_cases hc : isCenter hL i
        · rcases hc with ⟨a, b, hcomp, hi_eq⟩
          have hi_cv : i = centerVert hL a b := hi_eq
          subst hi_cv
          by_cases hret : isRetained a b
          · have h1 : z (centerVert hL a b) ≤ 4 * UParam := by
              have hle := hz_le4 (centerVert hL a b)
              have h16 : 2 ^ prodRank (centerVert hL a b) = UParam := by
                rw [centerVert_rank]; rfl
              rw [h16] at hle; exact hle
            have h2 : BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) ≤ 3 := by
              rw [X0_at_center hL hcomp]; cases k (centerVert hL a b) <;> simp [BipartiteBalance.credit]
            have hmul : z (centerVert hL a b) * BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) ≤
                4 * (3 * UParam) := by
              calc _ ≤ (4 * UParam) * 3 := Nat.mul_le_mul h1 h2
                _ = 4 * (3 * UParam) := by rw [Nat.mul_assoc, Nat.mul_comm UParam 3]
            have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            have hrt : retTerm (centerVert hL a b) = 4 * (3 * UParam) := by
              simp only [retTerm, hcond, decide_true, ite_true]
            rw [hrt]; omega
          · -- Unretained center: either `.active` or `.dormant`, so `credit = 0`!
            have hunret : isUnretCenter (centerVert hL a b) := ⟨a, b, hcomp, hret, rfl⟩
            have hcred0 : BipartiteBalance.credit (k (centerVert hL a b)) (X0 hL (centerVert hL a b)) = 0 := by
              by_cases ha : 1 ≤ BipartiteBalance.arrivals G.verts y (centerVert hL a b)
              · have hka : k (centerVert hL a b) = .active := (hk_active _).mpr ⟨hunret, ha⟩
                rw [hka]; rfl
              · have hkd : k (centerVert hL a b) = .dormant := (hk_dormant _).mpr ⟨hunret, by omega⟩
                rw [hkd]; rfl
            rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
        · have hx0 := X0_zero_of_other hL ho hc
          have hcred0 : BipartiteBalance.credit (k i) (X0 hL i) = 0 := by
            rw [hx0]; cases k i <;> rfl
          rw [hcred0, Nat.mul_zero]; exact Nat.zero_le _
    have hsum_le : BipartiteBalance.total G.verts (fun i => z i * BipartiteBalance.credit (k i) (X0 hL i)) ≤
        BipartiteBalance.total G.verts origTerm + BipartiteBalance.total G.verts retTerm := by
      rw [← total_add_fn]
      exact total_le_total G.verts _ _ (fun i _ => hpoint i)
    have ho_tot : BipartiteBalance.total G.verts origTerm = 4 * P0Param L :=
      total_ite_eq G.nodup (G.complete (p0 L, p0 L)) (4 * P0Param L)
    have hr_tot : BipartiteBalance.total G.verts retTerm ≤ 4 * (3 * UParam * (8 * BParam L)) := by
      rw [total_over_centers hL retTerm (fun p hnc => by
        have hno : ¬ ∃ a b, Comp L a b ∧ isRetained a b ∧ p = centerVert hL a b := by
          rintro ⟨a, b, hcomp, _, rfl⟩; exact hnc ⟨a, b, hcomp, rfl⟩
        simp [retTerm, hno])]
      have hrewrite : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then retTerm (centerVert hL a b) else 0)) =
          (4 * (3 * UParam)) * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b =>
              if Comp L a b ∧ @decide (isRetained a b) (Classical.propDecidable _) then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        rw [← total_scale_left]
        apply total_congr; intro b _
        by_cases hcomp : Comp L a b
        · by_cases hret : isRetained a b
          · have hcond : ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' :=
              ⟨a, b, hcomp, hret, rfl⟩
            simp [retTerm, hcomp, hret, hcond]
          · have hno : ¬ ∃ a' b', Comp L a' b' ∧ isRetained a' b' ∧ centerVert hL a b = centerVert hL a' b' := by
              rintro ⟨a', b', _, hret', heq⟩
              have ⟨ea, eb⟩ := centerVert_inj heq
              subst ea; subst eb; exact hret hret'
            simp [retTerm, hcomp, hret, hno]
        · simp [hcomp]
      rw [hrewrite]
      have hcnt := retained_count_le cs
      have hcnt8 : cs.length * BParam L ≤ 8 * BParam L := Nat.mul_le_mul_right _ hcs_len
      calc (4 * (3 * UParam)) * _
          ≤ (4 * (3 * UParam)) * (8 * BParam L) := Nat.mul_le_mul_left _ (Nat.le_trans hcnt hcnt8)
        _ = 4 * (3 * UParam * (8 * BParam L)) := Nat.mul_assoc 4 (3 * UParam) (8 * BParam L)
    rw [ho_tot] at hsum_le
    rw [Nat.mul_add]
    omega
  -- 12. Cancel factor 4 and invoke `BipartiteBalance.square_contradiction`!
  have hle_cancel : 2 ^ d ≤ P0Param L + 3 * UParam * (8 * BParam L) := by
    rw [hlhs] at hcert
    have h4 : 4 * 2 ^ d ≤ 4 * (P0Param L + 3 * UParam * (8 * BParam L)) := Nat.le_trans hcert hrhs
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have heq_p0 : P0Param L + 24 * 65536 * BParam L + 1 = 2 ^ d := by
    unfold P0Param UParam d
    have hlt := hb.2.2.2.2
    unfold UParam at hlt
    omega
  exact BipartiteBalance.square_contradiction (P0Param L) (BParam L) (2 ^ d) heq_p0 hle_cancel

/-- Exact-budget losing witness of mass `F^2` on `J(L) □ J(L)` obtained by trimming excess from `(p0, p0)`. -/
def X0Exact {L : Nat} (hL : 4 ≤ L) : Board (PVert L) := fun p =>
  if p = (p0 L, p0 L) then 2 ^ (2 * DParam L) - 3 * (L * BParam L)
  else if @decide (isCenter hL p) (Classical.propDecidable _) then 3
  else 0

theorem X0Exact_mass_and_loss {L : Nat} (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) = FParam L * FParam L ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  let G := Cart (JGraph L hL) (JGraph L hL)
  have h3LB_le : 3 * (L * BParam L) < 2 ^ (2 * DParam L) := by
    have h1 := hb.2.2.2.1
    have hU : 1 ≤ UParam := by unfold UParam; omega
    have h2 : 3 * (L * BParam L) ≤ 3 * (L * BParam L) * UParam := Nat.le_mul_of_pos_right _ hU
    have h3 : 2 ^ (2 * DParam L - 3) ≤ 2 ^ (2 * DParam L) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle_board : boardLe (X0Exact hL) (X0 hL) := by
    intro p
    simp only [X0Exact, X0, P0Param]
    by_cases ho : p = (p0 L, p0 L)
    · simp only [ho, ite_true]
      have h24 : 24 * UParam * BParam L + 1 ≤ 3 * (L * BParam L) := by
        have h1 : 24 * UParam + 1 ≤ 3 * L := hb.2.1
        have hB : 1 ≤ BParam L := two_pow_pos _
        calc 24 * UParam * BParam L + 1
            ≤ 24 * UParam * BParam L + 1 * BParam L := by omega
          _ = (24 * UParam + 1) * BParam L := (Nat.add_mul _ _ _).symm
          _ ≤ (3 * L) * BParam L := Nat.mul_le_mul_right _ h1
          _ = 3 * (L * BParam L) := Nat.mul_assoc 3 L (BParam L)
      omega
    · simp only [ho, ite_false]; exact Nat.le_refl _
  have hloss : ¬ Solves G (X0Exact hL) (pD L, pD L) :=
    fun hs => X0_not_solves hL21 (solves_mono hle_board hs)
  have hmass : mass G (X0Exact hL) = FParam L * FParam L := by
    let origFn : PVert L → Nat := fun p => if p = (p0 L, p0 L) then 2 ^ (2 * DParam L) - 3 * (L * BParam L) else 0
    let centFn : PVert L → Nat := fun p => if @decide (isCenter hL p) (Classical.propDecidable _) then 3 else 0
    have hsplit : ∀ p, X0Exact hL p = origFn p + centFn p := by
      intro p; simp only [X0Exact, origFn, centFn]
      by_cases ho : p = (p0 L, p0 L)
      · subst ho; simp [p0_not_center hL]
      · simp [ho]
    unfold mass
    rw [total_congr G.verts (X0Exact hL) (fun p => origFn p + centFn p) (fun p _ => hsplit p), total_add_fn]
    rw [total_ite_eq G.nodup (G.complete (p0 L, p0 L))]
    have hc_sum : BipartiteBalance.total G.verts centFn = 3 * (L * BParam L) := by
      rw [total_over_centers hL centFn (fun p hnc => by simp [centFn, hnc])]
      have h3 : BipartiteBalance.total (allLetters L) (fun a =>
          BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then centFn (centerVert hL a b) else 0)) =
          3 * BipartiteBalance.total (allLetters L) (fun a =>
            BipartiteBalance.total (allLetters L) (fun b => if Comp L a b then 1 else 0)) := by
        rw [← total_scale_left]
        apply total_congr; intro a _
        rw [← total_scale_left]
        apply total_congr; intro b _
        by_cases hc : Comp L a b
        · have hisc : isCenter hL (centerVert hL a b) := ⟨a, b, hc, rfl⟩
          simp [centFn, hc, hisc]
        · simp [hc]
      rw [h3, total_comp_pairs L]
    rw [hc_sum]
    have hFsq : FParam L * FParam L = 2 ^ (2 * DParam L) := by
      unfold FParam; rw [← Nat.pow_add]; congr 1; omega
    rw [hFsq]; omega
  exact ⟨hmass, hloss⟩

end

end BipartiteSquare


-- FactorPrice
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


namespace BipartiteSquare

/-!
# Exact Factor Pebbling Price `π(J(L)) = 2^D` (`FactorPrice.lean`)
Core Lean 4.34.1 formalization.

Proves `HasExactPrice (JGraph L hL) (FParam L)` symbolically for every `L ≥ 4`:
1. Lower bound `π(J) ≥ 2^D` via `not_solves_of_rankWeight_lt`.
2. Greedy path pushing and disjoint-stock hub delivery.
3. Upfront single-site word reduction onto the spine leaving residual `r` with `2r < 2^h`.
4. All internal spine and word targets.
5. Endpoint dichotomy, reverse endpoint `p_0`, and forward endpoint `p_D` (
   via dominant-rank selection and word-insertion paths).
-/

/-! ## 1. Factor Lower Bound `π(J) ≥ F = 2^D` -/

def lowerWitness (L : Nat) : Board (JVert L) := fun v =>
  if v = p0 L then FParam L - 1 else 0

theorem factor_lower_bound {L : Nat} (hL : 4 ≤ L) :
    mass (JGraph L hL) (lowerWitness L) + 1 = FParam L ∧
    ¬ Solves (JGraph L hL) (lowerWitness L) (pD L) := by
  have hF : 1 ≤ FParam L := two_pow_pos (DParam L)
  have hmass : mass (JGraph L hL) (lowerWitness L) = FParam L - 1 :=
    total_ite_eq (JGraph L hL).nodup ((JGraph L hL).complete (p0 L)) (FParam L - 1)
  have hPhi : rankWeight (JGraph L hL) JVert.rank (lowerWitness L) = FParam L - 1 := by
    unfold rankWeight
    have hc : BipartiteBalance.total (JGraph L hL).verts (fun v => lowerWitness L v * 2 ^ v.rank) =
              BipartiteBalance.total (JGraph L hL).verts (fun v => if v = p0 L then FParam L - 1 else 0) := by
      apply total_congr; intro v _
      by_cases hv : v = p0 L
      · subst hv; simp [lowerWitness, p0, JVert.rank]
      · simp [lowerWitness, hv]
    rw [hc, total_ite_eq (JGraph L hL).nodup ((JGraph L hL).complete (p0 L))]
  have hlt : rankWeight (JGraph L hL) JVert.rank (lowerWitness L) < 2 ^ (pD L).rank := by
    have hrD : (pD L).rank = DParam L := rfl
    rw [hPhi, hrD]; unfold FParam at hF ⊢; omega
  exact ⟨by omega, not_solves_of_rankWeight_lt (JGraph_rank_valid hL) hlt⟩

/-! ## 2. Batch Moves, Simple Paths, Path Pushing, and Hub Delivery -/

/-- Execute `k` legal pebbling moves along edge `u ~ v`, leaving all other vertices untouched. -/
def afterBatch {V : Type} [DecidableEq V] (C : Board V) (u v : V) (k : Nat) : Board V :=
  fun w => if w = u then C u - 2 * k else if w = v then C v + k else C w

theorem reach_batchMove {V : Type} [DecidableEq V] {G : Graph V} {C : Board V} {u v : V}
    (hadj : G.adj u v) (k : Nat) (hge : 2 * k ≤ C u) :
    Reach G C (afterBatch C u v k) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction k generalizing C with
  | zero =>
    have heq : afterBatch C u v 0 = C := by
      funext w; simp only [afterBatch]
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwv : w = v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv]
    rw [heq]; exact Reach.refl C
  | succ r ih =>
    let C₁ : Board V := fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w
    have hstep : Step G C C₁ := Step.move u v hadj (by omega)
      (by simp [C₁]) (by simp [C₁, huv.symm]) (fun w hwu hwv => by simp [C₁, hwu, hwv])
    have hge₁ : 2 * r ≤ C₁ u := by simp [C₁]; omega
    have hrest : Reach G C₁ (afterBatch C₁ u v r) := ih hge₁
    have heq : afterBatch C₁ u v r = afterBatch C u v (r + 1) := by
      funext w; simp only [afterBatch, C₁]
      by_cases hwu : w = u
      · subst hwu; simp only [ite_true]; omega
      · by_cases hwv : w = v
        · subst hwv; simp only [huv.symm, ite_false, ite_true]; omega
        · simp only [hwu, hwv, ite_false]
    rw [← heq]
    exact Reach.step hstep hrest

/-- Adjacent chain predicate on a list of vertices. -/
def AdjChain {V : Type} (G : Graph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ AdjChain G (v :: rest)

theorem adjChain_append {V : Type} {G : Graph V} {xs ys : List V} {u v : V}
    (h1 : AdjChain G (xs ++ [u])) (h2 : AdjChain G (v :: ys)) (hadj : G.adj u v) :
    AdjChain G (xs ++ [u] ++ v :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    exact ⟨hadj, h2⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, AdjChain] at h1 ⊢
      exact ⟨h1.1, hadj, h2⟩
    | cons b rest' =>
      simp only [List.cons_append, AdjChain] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem adjChain_reverse {V : Type} {G : Graph V} {xs : List V} (h : AdjChain G xs) :
    AdjChain G xs.reverse := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [AdjChain]
    | cons b rest' =>
      rcases h with ⟨hab, hrest⟩
      have hrev := ih hrest
      -- `(a :: b :: rest').reverse = (b :: rest').reverse ++ [a]`
      -- and `(b :: rest').reverse = rest'.reverse ++ [b]`
      have hsplit : (b :: rest').reverse = rest'.reverse ++ [b] := by simp
      have hfull : (a :: b :: rest').reverse = rest'.reverse ++ [b] ++ [a] := by
        simp [List.append_assoc]
      rw [hfull]
      rw [hsplit] at hrev
      exact adjChain_append hrev trivial (G.symm hab)

/-- Binary path weight `∑_{i=0}^d 2^i C(u_i)` along a vertex list `[u_0, u_1, ..., u_d]`. -/
def pathWeight {V : Type} (C : Board V) : List V → Nat
  | [] => 0
  | [u] => C u
  | u :: v :: rest => C u + 2 * pathWeight C (v :: rest)

theorem pathWeight_congr {V : Type} {C₁ C₂ : Board V} (xs : List V)
    (h : ∀ v ∈ xs, C₁ v = C₂ v) : pathWeight C₁ xs = pathWeight C₂ xs := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => exact h u (List.Mem.head [])
    | cons v rest' =>
      simp only [pathWeight]
      rw [h u (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail u hx))]

/-- Greedy path pushing: pushing along any `Nodup` adjacent chain `u :: rest`
    delivers at least `pathWeight C (u :: rest) / 2 ^ rest.length` pebbles to the last vertex,
    without touching any vertex outside `u :: rest`! -/
theorem path_push {V : Type} [DecidableEq V] {G : Graph V} :
    ∀ (rest : List V) (u : V) (C : Board V),
      (u :: rest).Nodup → AdjChain G (u :: rest) →
      ∃ C', Reach G C C' ∧
        (∀ w, w ∉ u :: rest → C' w = C w) ∧
        pathWeight C (u :: rest) / 2 ^ rest.length ≤ C' ((u :: rest).getLast (by simp)) := by
  intro rest
  induction rest with
  | nil =>
    intro u C _ _
    refine ⟨C, Reach.refl C, fun _ _ => rfl, ?_⟩
    simp [pathWeight]
  | cons v rest' ih =>
    intro u C hnodup hchain
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hu_not, hvr_nodup⟩
    rcases hchain with ⟨huv, hvr_chain⟩
    let k := C u / 2
    let C₁ := afterBatch C u v k
    have h1 : Reach G C C₁ := reach_batchMove huv k (by omega)
    rcases ih v C₁ hvr_nodup hvr_chain with ⟨C₂, h2, hother2, hdel2⟩
    refine ⟨C₂, h1.trans h2, ?_, ?_⟩
    · intro w hw
      have hwu : w ≠ u := fun h => hw (h ▸ List.Mem.head _)
      have hwvr : w ∉ v :: rest' := fun h => hw (List.Mem.tail u h)
      have hwv : w ≠ v := fun h => hwvr (h ▸ List.Mem.head _)
      rw [hother2 w hwvr]
      simp [C₁, afterBatch, hwu, hwv]
    · -- Compute `pathWeight C₁ (v :: rest') = pathWeight C (u :: v :: rest') / 2`
      have hpw : pathWeight C₁ (v :: rest') = pathWeight C (u :: v :: rest') / 2 := by
        have hC1v : C₁ v = C v + k := by
          have hvu : v ≠ u := fun h => hu_not (h ▸ List.Mem.head rest')
          simp [C₁, afterBatch, hvu]
        cases rest' with
        | nil =>
          simp only [pathWeight, hC1v, k]; omega
        | cons w rest'' =>
          have hrest_eq : pathWeight C₁ (w :: rest'') = pathWeight C (w :: rest'') := by
            apply pathWeight_congr
            intro x hx
            have hxu : x ≠ u := fun h => hu_not (List.Mem.tail v (h ▸ hx))
            have hxv : x ≠ v := by
              rw [List.nodup_cons] at hvr_nodup
              exact fun h => hvr_nodup.1 (h ▸ hx)
            simp [C₁, afterBatch, hxu, hxv]
          simp only [pathWeight, hC1v, hrest_eq, k]; omega
      have hlast : (u :: v :: rest').getLast (by simp) = (v :: rest').getLast (by simp) := rfl
      rw [hlast]
      rw [hpw] at hdel2
      have hdiv : pathWeight C (u :: v :: rest') / 2 ^ (v :: rest').length =
                  (pathWeight C (u :: v :: rest') / 2) / 2 ^ rest'.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact hdel2

/-- Exact `pathWeight` of an indicator pebble `1` at index `r` plus `c` pebbles at index `0`. -/
theorem pathWeight_ge_of_idx {V : Type} {C : Board V} :
    ∀ (xs : List V) (r : Nat) (hr : r < xs.length),
      C xs[r] * 2 ^ r ≤ pathWeight C xs := by
  intro xs
  induction xs with
  | nil => intro r hr; simp at hr
  | cons u rest ih =>
    intro r hr
    cases rest with
    | nil =>
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0; simp [pathWeight]
    | cons v rest' =>
      cases r with
      | zero => simp [pathWeight]
      | succ r' =>
        simp only [pathWeight, List.getElem_cons_succ]
        have hrec := ih r' (by simp at hr ⊢; omega)
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r') 2, ← Nat.mul_assoc, Nat.mul_comm (C _) 2, Nat.mul_assoc]
        have hmul := Nat.mul_le_mul_left 2 hrec
        omega

/-- Indicator board `e_v`. -/
def unitBoard {V : Type} [DecidableEq V] (v : V) (n : Nat) : Board V :=
  fun w => if w = v then n else 0

/-- Single helper delivery on a `Nodup` chain `o :: rest` of length `f + 1` ending at `z`:
    if `v = (o :: rest)[r]` (`1 ≤ r ≤ f`), then `(2^f - 2^r) e_o + e_v` reaches `≥ 1` pebble at `z`! -/
theorem reach_one_helper_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {o z v : V} {rest : List V} {r : Nat}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z)
    (hr_pos : 1 ≤ r) (hr_lt : r < (o :: rest).length)
    (hv_at : (o :: rest)[r] = v) :
    ∃ D', Reach G (boardAdd (unitBoard o (2 ^ rest.length - 2 ^ r)) (unitBoard v 1)) D' ∧
      1 ≤ D' z := by
  let B := boardAdd (unitBoard o (2 ^ rest.length - 2 ^ r)) (unitBoard v 1)
  rcases path_push rest o B hnodup hchain with ⟨C', hr, _, hdel⟩
  rw [hlast] at hdel
  have hr_le : r ≤ rest.length := by simp at hr_lt; omega
  have hpow_le : 2 ^ r ≤ 2 ^ rest.length := Nat.pow_le_pow_right (by omega) hr_le
  -- `pathWeight B (o :: rest) ≥ B o + 2^r * B v ≥ (2^f - 2^r) + 2^r = 2^f`
  have hpw_ge : 2 ^ rest.length ≤ pathWeight B (o :: rest) := by
    cases rest with
    | nil => simp at hr_lt; omega
    | cons u rest' =>
      have hbo : 2 ^ (u :: rest').length - 2 ^ r ≤ B o := by
        simp [B, boardAdd, unitBoard]
      have hbv : 1 ≤ B ((o :: u :: rest')[r]) := by
        rw [hv_at]; simp [B, boardAdd, unitBoard]
      have hidx := pathWeight_ge_of_idx (C := B) (u :: rest') (r - 1) (by simp at hr_lt ⊢; omega)
      have hget : (u :: rest')[r - 1]'(by simp at hr_lt ⊢; omega) = (o :: u :: rest')[r] := by
        cases r with
        | zero => omega
        | succ r' => rfl
      rw [hget] at hidx
      have hmul : 2 ^ (r - 1) ≤ B ((o :: u :: rest')[r]) * 2 ^ (r - 1) := by
        calc 2 ^ (r - 1) = 1 * 2 ^ (r - 1) := (Nat.one_mul _).symm
          _ ≤ B _ * 2 ^ (r - 1) := Nat.mul_le_mul_right _ hbv
      have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
        cases r with
        | zero => omega
        | succ r' => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
      simp only [pathWeight]
      omega
  have hpos : 0 < 2 ^ rest.length := two_pow_pos _
  have hdiv : 1 ≤ pathWeight B (o :: rest) / 2 ^ rest.length := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw_ge
  exact ⟨C', hr, Nat.le_trans hdiv hdel⟩

/-- Pure origin delivery on a `Nodup` chain `o :: rest` of length `f + 1` ending at `z`:
    `2^f e_o` reaches `≥ 1` pebble at `z`! -/
theorem reach_pure_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {o z : V} {rest : List V}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z) :
    ∃ D', Reach G (unitBoard o (2 ^ rest.length)) D' ∧ 1 ≤ D' z := by
  rcases path_push rest o (unitBoard o (2 ^ rest.length)) hnodup hchain with ⟨C', hr, _, hdel⟩
  rw [hlast] at hdel
  have hpw : 2 ^ rest.length ≤ pathWeight (unitBoard o (2 ^ rest.length)) (o :: rest) := by
    cases rest with
    | nil => simp [pathWeight, unitBoard]
    | cons _ _ => simp [pathWeight, unitBoard]
  have hpos : 0 < 2 ^ rest.length := two_pow_pos _
  have hdiv : 1 ≤ pathWeight (unitBoard o (2 ^ rest.length)) (o :: rest) / 2 ^ rest.length := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw
  exact ⟨C', hr, Nat.le_trans hdiv hdel⟩

/-- Superpose `m` identical pure deliveries `o -> z`: `(m * 2^f) e_o` reaches `≥ m` pebbles at `z`. -/
theorem reach_multi_pure {V : Type} [DecidableEq V] {G : Graph V}
    {o z : V} {rest : List V}
    (hnodup : (o :: rest).Nodup) (hchain : AdjChain G (o :: rest))
    (hlast : (o :: rest).getLast (by simp) = z) :
    ∀ m : Nat, ∃ D', Reach G (unitBoard o (m * 2 ^ rest.length)) D' ∧ m ≤ D' z := by
  intro m
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨unitBoard o 0, Reach.refl _, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨D₁, hr1, hz1⟩
    rcases reach_pure_delivery hnodup hchain hlast with ⟨D₂, hr2, hz2⟩
    have hadd : unitBoard o ((k + 1) * 2 ^ rest.length) =
                boardAdd (unitBoard o (k * 2 ^ rest.length)) (unitBoard o (2 ^ rest.length)) := by
      funext w; simp only [boardAdd, unitBoard]
      by_cases hwo : w = o
      · subst hwo; simp only [ite_true, Nat.add_mul, Nat.one_mul]
      · simp [hwo]
    rw [hadd]
    exact ⟨boardAdd D₁ D₂, hr1.superpose hr2, by simp only [boardAdd]; omega⟩

/-- Board representing the multiset of chosen tokens `toks : List (V × Nat)`. -/
def tokenBoard {V : Type} [DecidableEq V] : List (V × Nat) → Board V
  | [] => fun _ => 0
  | p :: rest => boardAdd (unitBoard p.1 1) (tokenBoard rest)

/-- Disjoint-stock Hub Delivery Theorem:
    Given hub `z` at distance `f` from `o` and `D - f` from `b`, if `toks` is a list of
    `k ≤ 2^(D - f)` chosen pebbles with `tokenBoard toks ≤ C` (all off `o`), each `(v, r) ∈ toks`
    having a `Nodup` chain `o -> z` of length `f` passing through `v` at index `1 ≤ r ≤ f`,
    and `2^D ≤ C o + ∑_{(v,r) ∈ toks} 2^r`, then `C` solves `b`! -/
theorem hub_delivery {V : Type} [DecidableEq V] {G : Graph V}
    {C : Board V} {o z b : V} {D f : Nat} (hf : f ≤ D)
    {oz_rest : List V} (hoz_nd : (o :: oz_rest).Nodup) (hoz_ch : AdjChain G (o :: oz_rest))
    (hoz_len : oz_rest.length = f) (hoz_last : (o :: oz_rest).getLast (by simp) = z)
    {zb_rest : List V} (hzb_nd : (z :: zb_rest).Nodup) (hzb_ch : AdjChain G (z :: zb_rest))
    (hzb_len : zb_rest.length = D - f) (hzb_last : (z :: zb_rest).getLast (by simp) = b)
    (toks : List (V × Nat))
    (htoks_len : toks.length ≤ 2 ^ (D - f))
    (htoks_off : ∀ p ∈ toks, p.1 ≠ o)
    (htoks_sub : boardLe (tokenBoard toks) C)
    (htoks_paths : ∀ p ∈ toks, 1 ≤ p.2 ∧ p.2 ≤ f ∧
      ∃ rest : List V, (o :: rest).Nodup ∧ AdjChain G (o :: rest) ∧
        rest.length = f ∧ (o :: rest).getLast (by simp) = z ∧
        ∃ hr : p.2 < (o :: rest).length, (o :: rest)[p.2] = p.1)
    (hbudget : 2 ^ D ≤ C o + BipartiteBalance.total toks (fun p => 2 ^ p.2)) :
    Solves G C b := by
  -- Step 1: Superpose all helper deliveries in `toks`, using `cost = ∑_{p ∈ toks} (2^f - 2^{p.2})` at `o`
  have hhelpers : ∀ (ts : List (V × Nat)),
      (∀ p ∈ ts, 1 ≤ p.2 ∧ p.2 ≤ f ∧
        ∃ rest : List V, (o :: rest).Nodup ∧ AdjChain G (o :: rest) ∧
          rest.length = f ∧ (o :: rest).getLast (by simp) = z ∧
          ∃ hr : p.2 < (o :: rest).length, (o :: rest)[p.2] = p.1) →
      ∃ D', Reach G (boardAdd (unitBoard o (BipartiteBalance.total ts (fun p => 2 ^ f - 2 ^ p.2))) (tokenBoard ts)) D' ∧
        ts.length ≤ D' z := by
    intro ts
    induction ts with
    | nil =>
      intro _
      exact ⟨boardAdd (unitBoard o 0) (tokenBoard []), Reach.refl _, Nat.zero_le _⟩
    | cons p rest ih =>
      intro hps
      rcases hps p (List.Mem.head rest) with ⟨hr1, hrf, pr, hnd, hch, hlen, hlast, hrlt, hvat⟩
      rcases ih (fun q hq => hps q (List.Mem.tail p hq)) with ⟨D_rest, hr_rest, hz_rest⟩
      rcases reach_one_helper_delivery hnd hch hlast hr1 hrlt hvat with ⟨D_p, hr_p, hz_p⟩
      rw [hlen] at hr_p
      have hcomm : boardAdd (unitBoard o (BipartiteBalance.total (p :: rest) (fun q => 2 ^ f - 2 ^ q.2)))
                     (tokenBoard (p :: rest)) =
                   boardAdd (boardAdd (unitBoard o (2 ^ f - 2 ^ p.2)) (unitBoard p.1 1))
                     (boardAdd (unitBoard o (BipartiteBalance.total rest (fun q => 2 ^ f - 2 ^ q.2))) (tokenBoard rest)) := by
        funext w
        simp only [boardAdd, tokenBoard, total_cons, unitBoard]
        by_cases hwo : w = o
        · simp only [hwo, ite_true]; omega
        · simp only [hwo, ite_false]; omega
      rw [hcomm]
      refine ⟨boardAdd D_p D_rest, hr_p.superpose hr_rest, ?_⟩
      simp only [boardAdd, List.length_cons]; omega
  rcases hhelpers toks htoks_paths with ⟨D_h, hr_h, hz_h⟩
  -- Step 2: Superpose `2^(D - f) - toks.length` pure deliveries `o -> z`
  let qPure := 2 ^ (D - f) - toks.length
  rcases reach_multi_pure hoz_nd hoz_ch hoz_last qPure with ⟨D_p, hr_p, hz_p⟩
  rw [hoz_len] at hr_p
  -- Step 3: Check total used stock ≤ C pointwise!
  let needO := BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + qPure * 2 ^ f
  have hcost_sum : BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + BipartiteBalance.total toks (fun p => 2 ^ p.2) =
      toks.length * 2 ^ f := by
    rw [← total_add_fn]
    have hc : BipartiteBalance.total toks (fun p => (2 ^ f - 2 ^ p.2) + 2 ^ p.2) =
              BipartiteBalance.total toks (fun _ => 1 * 2 ^ f) := by
      apply total_congr; intro p hp
      have hpf := (htoks_paths p hp).2.1
      have hpow : 2 ^ p.2 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) hpf
      omega
    rw [hc, total_scale_right, total_const_one]
  have hpowD : 2 ^ (D - f) * 2 ^ f = 2 ^ D := by
    rw [← Nat.pow_add]; congr 1; omega
  have hneed_le : needO ≤ C o := by
    have h1 : needO + BipartiteBalance.total toks (fun p => 2 ^ p.2) = 2 ^ D := by
      calc needO + BipartiteBalance.total toks (fun p => 2 ^ p.2)
          = (BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2) + BipartiteBalance.total toks (fun p => 2 ^ p.2)) +
              qPure * 2 ^ f := by omega
        _ = toks.length * 2 ^ f + qPure * 2 ^ f := by rw [hcost_sum]
        _ = (toks.length + qPure) * 2 ^ f := (Nat.add_mul _ _ _).symm
        _ = 2 ^ (D - f) * 2 ^ f := by congr 1; omega
        _ = 2 ^ D := hpowD
    omega
  have htok_o0 : tokenBoard toks o = 0 := by
    have haux : ∀ (ts : List (V × Nat)), (∀ p ∈ ts, p.1 ≠ o) → tokenBoard ts o = 0 := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons p rest ih =>
        have hpo : p.1 ≠ o := hts p (List.Mem.head rest)
        have hr0 := ih (fun q hq => hts q (List.Mem.tail p hq))
        simp only [tokenBoard, boardAdd, unitBoard, hpo.symm, ite_false, hr0]
    exact haux toks htoks_off
  have hsub : boardLe
      (boardAdd (boardAdd (unitBoard o (BipartiteBalance.total toks (fun p => 2 ^ f - 2 ^ p.2))) (tokenBoard toks))
                (unitBoard o (qPure * 2 ^ f))) C := by
    intro w
    by_cases hwo : w = o
    · subst hwo
      simp only [boardAdd, unitBoard, ite_true, htok_o0, Nat.add_zero]
      exact hneed_le
    · simp only [boardAdd, unitBoard, hwo, ite_false, Nat.zero_add, Nat.add_zero]
      exact htoks_sub w
  rcases (hr_h.superpose hr_p).mono hsub with ⟨C_z, hr_z, hle_z⟩
  have hz_cnt : 2 ^ (D - f) ≤ C_z z := by
    have h1 := hle_z z
    simp only [boardAdd] at h1
    omega
  -- Step 4: Push `2^(D - f)` pebbles along `z -> b`!
  rcases path_push zb_rest z C_z hzb_nd hzb_ch with ⟨C_fin, hr_fin, _, hdel_fin⟩
  rw [hzb_last, hzb_len] at hdel_fin
  have hpw_zb : 2 ^ (D - f) ≤ pathWeight C_z (z :: zb_rest) := by
    cases zb_rest with
    | nil => simp [pathWeight]; exact hz_cnt
    | cons _ _ => simp [pathWeight]; omega
  have hpos : 0 < 2 ^ (D - f) := two_pow_pos _
  have hwin : 1 ≤ pathWeight C_z (z :: zb_rest) / 2 ^ (D - f) := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hpw_zb
  exact ⟨C_fin, hr_z.trans hr_fin, Nat.le_trans hwin hdel_fin⟩

/-! ## 3. Explicit Spine & Word-Graph `Nodup` Chains -/

/-- Increasing spine list `[p_{a}, p_{a+1}, ..., p_{a+k}]`. -/
def spineList {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) : List (JVert L) :=
  match k with
  | 0 => [JVert.spine a hk]
  | r + 1 => JVert.spine a (by omega) :: spineList (a + 1) r (by omega)

theorem spineList_length {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).length = k + 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ r ih => simp [spineList, ih]

theorem mem_spineList_iff {L : Nat} {a k : Nat} {hk : a + k ≤ DParam L} {v : JVert L} :
    v ∈ spineList a k hk ↔ ∃ j hj, a ≤ j ∧ j ≤ a + k ∧ v = JVert.spine j hj := by
  induction k generalizing a with
  | zero =>
    simp only [spineList, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨a, hk, Nat.le_refl _, by omega, rfl⟩
    · rintro ⟨j, hj, h1, h2, rfl⟩
      have : j = a := by omega
      subst this; rfl
  | succ r ih =>
    simp only [spineList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, h1, h2, rfl⟩)
      · exact ⟨a, by omega, Nat.le_refl _, by omega, rfl⟩
      · exact ⟨j, hj, by omega, by omega, rfl⟩
    · rintro ⟨j, hj, h1, h2, rfl⟩
      by_cases hja : j = a
      · subst hja; left; rfl
      · right; exact ⟨j, hj, by omega, by omega, rfl⟩

theorem spineList_nodup {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).Nodup := by
  induction k generalizing a with
  | zero => simp [spineList]
  | succ r ih =>
    simp only [spineList]
    rw [List.nodup_cons]
    refine ⟨?_, ih (a + 1) (by omega)⟩
    rw [mem_spineList_iff]
    rintro ⟨j, _, h1, _, heq⟩
    have hr := congrArg JVert.rank heq
    simp only [JVert.rank] at hr
    omega

theorem spineList_adjChain {L : Nat} (hL : 4 ≤ L) (a k : Nat) (hk : a + k ≤ DParam L) :
    AdjChain (JGraph L hL) (spineList a k hk) := by
  induction k generalizing a with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero =>
      simp only [spineList, AdjChain]
      exact ⟨Or.inl (JUp.spine_step a hk), trivial⟩
    | succ r' =>
      simp only [spineList, AdjChain] at ih ⊢
      exact ⟨Or.inl (JUp.spine_step a (by omega)), ih (a + 1) (by omega)⟩

theorem spineList_head {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).head (by cases k <;> simp [spineList]) = JVert.spine a (by omega) := by
  cases k <;> rfl

theorem JVert.spine_eq_cast {L : Nat} {j₁ j₂ : Nat} {hj₁ : j₁ ≤ DParam L} {hj₂ : j₂ ≤ DParam L}
    (h : j₁ = j₂) : JVert.spine j₁ hj₁ = JVert.spine j₂ hj₂ := by
  subst h; rfl

theorem getLast_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) :
    l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

theorem list_eq_init_snoc {α : Type} : ∀ (l : List α) (h : l ≠ []),
    ∃ pre : List α, l = pre ++ [l.getLast h]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], rfl⟩
  | x :: y :: rest, _ => by
    rcases list_eq_init_snoc (y :: rest) (by simp) with ⟨pre, hpre⟩
    refine ⟨x :: pre, ?_⟩
    have hlast : (x :: y :: rest).getLast (by simp) = (y :: rest).getLast (by simp) := rfl
    rw [hlast, List.cons_append, ← hpre]

theorem nodup_reverse_of_nodup {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih ht, by simp, ?_⟩
    intro x hx y hy hxy; subst hxy
    rw [List.mem_singleton] at hy; subst hy
    rw [List.mem_reverse] at hx
    exact ha hx

theorem spineList_last {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    (spineList a k hk).getLast (by cases k <;> simp [spineList]) = JVert.spine (a + k) hk := by
  induction k generalizing a with
  | zero => rfl
  | succ r ih =>
    have hne : spineList (L := L) (a + 1) r (by omega) ≠ [] := by cases r <;> simp [spineList]
    have hstep : (JVert.spine (L := L) a (by omega) :: spineList (L := L) (a + 1) r (by omega)).getLast (by simp) =
                 (spineList (L := L) (a + 1) r (by omega)).getLast hne := List.getLast_cons hne
    change (JVert.spine (L := L) a (by omega) :: spineList (L := L) (a + 1) r (by omega)).getLast (by simp) = _
    rw [hstep, ih (a + 1) (by omega)]
    exact JVert.spine_eq_cast (by omega)

/-- Exact `pathWeight` of `spineList a k hk` equals `∑_{i=0}^k 2^i C(p_{a+i})`. -/
theorem pathWeight_spineList {L : Nat} (C : Board (JVert L)) (a k : Nat) (hk : a + k ≤ DParam L) :
    pathWeight C (spineList a k hk) =
    BipartiteBalance.total (finList (k + 1)) (fun i => C (JVert.spine (a + i.val) (by omega)) * 2 ^ i.val) := by
  induction k generalizing a with
  | zero =>
    simp [spineList, pathWeight, finList]
  | succ r ih =>
    have hpw : pathWeight C (spineList a (r + 1) hk) =
               C (JVert.spine a (by omega)) + 2 * pathWeight C (spineList (a + 1) r (by omega)) := by
      cases r <;> rfl
    rw [hpw, ih (a + 1) (by omega)]
    have hfin_shift : ∀ (n : Nat) (f : Nat → Nat),
        f 0 + 2 * BipartiteBalance.total (finList n) (fun i => f (i.val + 1) * 2 ^ i.val) =
        BipartiteBalance.total (finList (n + 1)) (fun j => f j.val * 2 ^ j.val) := by
      intro n f
      induction n with
      | zero => simp [finList]
      | succ m ihm =>
        simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero] at ihm ⊢
        simp only [Fin.val_castSucc, Fin.val_last] at ihm ⊢
        rw [Nat.mul_add, ← Nat.add_assoc, ihm]
        congr 1
        rw [Nat.pow_succ]
        calc 2 * (f (m + 1) * 2 ^ m) = (2 * f (m + 1)) * 2 ^ m := (Nat.mul_assoc _ _ _).symm
          _ = (f (m + 1) * 2) * 2 ^ m := by rw [Nat.mul_comm 2 (f (m + 1))]
          _ = f (m + 1) * (2 ^ m * 2) := by rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
    have hres := hfin_shift (r + 1) (fun t => if h : a + t ≤ DParam L then C (JVert.spine (a + t) h) else 0)
    have hL1 : BipartiteBalance.total (finList (r + 1)) (fun i => C (JVert.spine (a + 1 + i.val) (by omega)) * 2 ^ i.val) =
               BipartiteBalance.total (finList (r + 1)) (fun i =>
                 (if h : a + (i.val + 1) ≤ DParam L then C (JVert.spine (a + (i.val + 1)) h) else 0) * 2 ^ i.val) := by
      apply total_congr; intro i _
      have hle : a + (i.val + 1) ≤ DParam L := by omega
      simp only [hle, dite_true]
      congr 2
      exact JVert.spine_eq_cast (by omega)
    have hR1 : BipartiteBalance.total (finList (r + 2)) (fun j => C (JVert.spine (a + j.val) (by omega)) * 2 ^ j.val) =
               BipartiteBalance.total (finList (r + 2)) (fun j =>
                 (if h : a + j.val ≤ DParam L then C (JVert.spine (a + j.val) h) else 0) * 2 ^ j.val) := by
      apply total_congr; intro j _
      have hle : a + j.val ≤ DParam L := by omega
      simp only [hle, dite_true]
    rw [hL1, hR1, ← hres]
    have h0 : a + 0 ≤ DParam L := by omega
    have h0eq : (if h : a + 0 ≤ DParam L then C (JVert.spine (a + 0) h) else 0) = C (JVert.spine a (by omega)) := by
      simp only [h0, dite_true]
      exact congrArg C (JVert.spine_eq_cast (Nat.add_zero a))
    rw [h0eq]

theorem head_eq_of_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

theorem spineList_ne_nil {L : Nat} (a k : Nat) (hk : a + k ≤ DParam L) :
    spineList (L := L) a k hk ≠ [] := by
  cases k <;> simp [spineList]

theorem total_finList_cast {a b : Nat} (h : a = b) (f : Nat → Nat) :
    BipartiteBalance.total (finList a) (fun i => f i.val) =
    BipartiteBalance.total (finList b) (fun i => f i.val) := by
  subst h; rfl

theorem total_finList_head_split : ∀ (q : Nat) (g : Fin (q + 1) → Nat),
    BipartiteBalance.total (finList (q + 1)) g =
    g ⟨0, Nat.zero_lt_succ q⟩ + BipartiteBalance.total (finList q) (fun i => g ⟨i.val + 1, by omega⟩) := by
  intro q
  induction q with
  | zero => intro g; simp [finList]
  | succ s ih =>
    intro g
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have h1 := ih (fun j => g (Fin.castSucc j))
    simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero] at h1
    rw [h1, Nat.add_assoc]
    congr 1

theorem head_le_pathWeight {V : Type} (C : Board V) (u : V) (rest : List V) :
    C u ≤ pathWeight C (u :: rest) := by
  cases rest <;> simp [pathWeight]

/-- Exact `pathWeight` of `(spineList a k hk).reverse` equals `∑_{i=0}^k 2^(k - i) C(p_{a+i})`. -/
theorem pathWeight_spineList_reverse {L : Nat} (C : Board (JVert L)) (a k : Nat) (hk : a + k ≤ DParam L) :
    pathWeight C (spineList a k hk).reverse =
    BipartiteBalance.total (finList (k + 1)) (fun i => C (JVert.spine (a + i.val) (by omega)) * 2 ^ (k - i.val)) := by
  have hpw_snoc : ∀ (xs : List (JVert L)) (u : JVert L), xs ≠ [] →
      pathWeight C (xs ++ [u]) = pathWeight C xs + C u * 2 ^ xs.length := by
    intro xs u
    induction xs with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => simp only [List.cons_append, List.nil_append, pathWeight, List.length_singleton, Nat.pow_one]; rw [Nat.mul_comm]
      | cons y rest' =>
        have hcons : y :: (rest' ++ [u]) = (y :: rest') ++ [u] := rfl
        simp only [List.cons_append, pathWeight, List.length_cons]
        rw [hcons, ih (by simp)]
        simp only [List.length_cons]
        have hpow : 2 ^ (rest'.length + 1 + 1) = 2 * 2 ^ (rest'.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [Nat.mul_add, hpow, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (C u)]
        omega
  induction k generalizing a with
  | zero =>
    simp [spineList, pathWeight, finList]
  | succ r ih =>
    have hrev : (spineList a (r + 1) hk).reverse =
                (spineList (a + 1) r (by omega)).reverse ++ [JVert.spine a (by omega)] := by
      simp [spineList]
    have hne : (spineList (L := L) (a + 1) r (by omega)).reverse ≠ [] := by
      intro h; have hlen := congrArg List.length h
      rw [List.length_reverse, spineList_length] at hlen; simp at hlen
    rw [hrev, hpw_snoc _ _ hne, List.length_reverse, spineList_length, ih (a + 1) (by omega)]
    have hfin_rev : ∀ (n : Nat) (f : Nat → Nat),
        BipartiteBalance.total (finList n) (fun i => f (i.val + 1) * 2 ^ (n - 1 - i.val)) + f 0 * 2 ^ n =
        BipartiteBalance.total (finList (n + 1)) (fun j => f j.val * 2 ^ (n - j.val)) := by
      intro n f
      cases n with
      | zero => simp [finList]
      | succ m =>
        rw [total_finList_head_split (m + 1), Nat.add_comm]
        simp only [Nat.sub_zero]
        congr 1
        apply total_congr; intro i _
        have heq : m + 1 - (i.val + 1) = m - i.val := by omega
        simp only [Nat.add_sub_cancel, heq]
    have hres := hfin_rev (r + 1) (fun t => if h : a + t ≤ DParam L then C (JVert.spine (a + t) h) else 0)
    have hL1 : BipartiteBalance.total (finList (r + 1)) (fun i => C (JVert.spine (a + 1 + i.val) (by omega)) * 2 ^ (r - i.val)) =
               BipartiteBalance.total (finList (r + 1)) (fun i =>
                 (if h : a + (i.val + 1) ≤ DParam L then C (JVert.spine (a + (i.val + 1)) h) else 0) * 2 ^ (r + 1 - 1 - i.val)) := by
      apply total_congr; intro i _
      have hle : a + (i.val + 1) ≤ DParam L := by omega
      simp only [hle, dite_true, Nat.add_sub_cancel]
      congr 2
      exact JVert.spine_eq_cast (by omega)
    have hR1 : BipartiteBalance.total (finList (r + 2)) (fun j => C (JVert.spine (a + j.val) (by omega)) * 2 ^ (r + 1 - j.val)) =
               BipartiteBalance.total (finList (r + 2)) (fun j =>
                 (if h : a + j.val ≤ DParam L then C (JVert.spine (a + j.val) h) else 0) * 2 ^ (r + 1 - j.val)) := by
      apply total_congr; intro j _
      have hle : a + j.val ≤ DParam L := by omega
      simp only [hle, dite_true]
    rw [hL1, hR1, ← hres]
    have h0 : a + 0 ≤ DParam L := by omega
    have h0eq : (if h : a + 0 ≤ DParam L then C (JVert.spine (a + 0) h) else 0) = C (JVert.spine a (by omega)) := by
      simp only [h0, dite_true]
      exact congrArg C (JVert.spine_eq_cast (Nat.add_zero a))
    rw [h0eq]

/-- Convert any `JUpPath L u v` into an explicit strictly rank-increasing `Nodup` `AdjChain`. -/
theorem jUpPath_to_chain {L : Nat} (hL : 4 ≤ L) {u v : JVert L} (hp : JUpPath L u v) :
    ∃ rest : List (JVert L),
      (u :: rest).Nodup ∧ AdjChain (JGraph L hL) (u :: rest) ∧
      rest.length = v.rank - u.rank ∧
      (u :: rest).getLast (by simp) = v ∧
      (∀ x ∈ rest, u.rank < x.rank) ∧
      (∀ x ∈ u :: rest, x.rank ≤ v.rank) := by
  induction hp with
  | refl x =>
    refine ⟨[], by simp, trivial, by simp, rfl, ?_, ?_⟩
    · intro _ h; cases h
    · intro w hw
      cases hw with
      | head => exact Nat.le_refl _
      | tail _ hm => cases hm
  | @step x y z hxy hyz ih =>
    rcases ih with ⟨rest, hnd, hch, hlen, hlast, hgt, hle_z⟩
    have hr := JUp.rank_succ (hL := hL) hxy
    have hle := JUpPath.rank_le hL hyz
    refine ⟨y :: rest, ?_, ⟨Or.inl hxy, hch⟩, ?_, hlast, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      cases hmem with
      | head => omega
      | tail _ hm => have := hgt x hm; omega
    · simp only [List.length_cons]; omega
    · intro w hw
      cases hw with
      | head => omega
      | tail _ hm => have := hgt w hm; omega
    · intro w hw
      cases hw with
      | head => omega
      | tail _ hm => exact hle_z w hm

/-- Every vertex `v` of `J(L)` lies on an increasing `JUpPath` from `p_0` to `p_D`! -/
theorem jUpPath_from_p0 {L : Nat} (hL : 4 ≤ L) (v : JVert L) :
    JUpPath L (p0 L) v := by
  have hspine : ∀ j (hj : j ≤ DParam L), JUpPath L (p0 L) (JVert.spine j hj) := by
    intro j
    induction j with
    | zero => intro _; exact JUpPath.refl _
    | succ r ih =>
      intro hr
      exact (ih (by omega)).trans (JUpPath.step (JUp.spine_step r hr) (JUpPath.refl _))
  cases v with
  | spine j hj => exact hspine j hj
  | word j hj7 hjD w hlen =>
    by_cases hj8 : j = 8
    · subst hj8
      have hh := hParam_ge hL
      have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
      cases hwl : w.letters with
      | nil => exact absurd hwl w.ne_nil
      | cons a t =>
        cases t with
        | cons _ _ => simp [hwl] at hlen1
        | nil =>
          have hweq : w = singleWord a := Word.ext hwl
          subst hweq
          have h1 := hspine 6 (by have := DParam_ge hL; omega)
          have h2 : JUp L (JVert.spine 6 (by have := DParam_ge hL; omega)) (word7 hL a) :=
            JUp.spine_to_word 7 (Nat.le_refl 7) (by have := DParam_ge hL; omega) (by omega)
              (singleWord a) (singleWord_len_le a _)
          have h3 : JUp L (word7 hL a) (JVert.word 8 hj7 hjD (singleWord a) hlen) :=
            JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen
          exact h1.trans (JUpPath.step h2 (JUpPath.step h3 (JUpPath.refl _)))
    · exact (hspine (j - 1) (by omega)).trans
        (JUpPath.step (JUp.spine_to_word j hj7 hjD hj8 w hlen) (JUpPath.refl _))

theorem jUpPath_to_pD {L : Nat} (v : JVert L) :
    JUpPath L v (pD L) := by
  have hspine : ∀ k j (hj : j + k = DParam L), JUpPath L (JVert.spine j (by omega)) (pD L) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have : j = DParam L := by omega
      subst this; exact JUpPath.refl _
    | succ r ih =>
      intro j hj
      exact JUpPath.step (JUp.spine_step j (by omega)) (ih (j + 1) (by omega))
  cases v with
  | spine j hj => exact hspine (DParam L - j) j (by omega)
  | word j hj7 hjD w hlen =>
    rcases word_repeat_path hj7 hjD (Nat.le_refl _) w hlen with ⟨hlen_top, hrep⟩
    exact hrep.trans (JUpPath.step (JUp.word_to_top (by omega) (Nat.le_refl _) w hlen_top) (JUpPath.refl _))

/-- Spine increasing path between any two spine ranks `a ≤ b`. -/
theorem jUpPath_spine {L : Nat} {a b : Nat} (hab : a ≤ b) (hb : b ≤ DParam L) :
    JUpPath L (JVert.spine a (Nat.le_trans hab hb)) (JVert.spine b hb) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact JUpPath.refl _
  | succ r ih =>
    exact (ih (by omega) (by omega)).trans
      (JUpPath.step (JUp.spine_step (a + r) hb) (JUpPath.refl _))

/-- Concatenate two `JUpPath`s `u -> v -> w` into a single `Nodup` `AdjChain` with `v` at index `v.rank - u.rank`. -/
theorem concat_jUpPaths {L : Nat} (hL : 4 ≤ L) {u v w : JVert L}
    (h1 : JUpPath L u v) (h2 : JUpPath L v w) :
    ∃ rest : List (JVert L),
      (u :: rest).Nodup ∧ AdjChain (JGraph L hL) (u :: rest) ∧
      rest.length = w.rank - u.rank ∧
      (u :: rest).getLast (by simp) = w ∧
      ∃ hr : v.rank - u.rank < (u :: rest).length, (u :: rest)[v.rank - u.rank] = v := by
  rcases jUpPath_to_chain hL h1 with ⟨r1, hnd1, hch1, hlen1, hlast1, _, hle1⟩
  rcases jUpPath_to_chain hL h2 with ⟨r2, hnd2, hch2, hlen2, hlast2, hgt2, _⟩
  have hr1 := JUpPath.rank_le hL h1
  have hr2 := JUpPath.rank_le hL h2
  have hnd : (u :: (r1 ++ r2)).Nodup := by
    have heq : u :: (r1 ++ r2) = (u :: r1) ++ r2 := rfl
    rw [heq, List.nodup_append]
    rw [List.nodup_cons] at hnd2
    refine ⟨hnd1, hnd2.2, ?_⟩
    intro x hx y hy hxy; subst hxy
    have h1x := hle1 x hx
    have h2x := hgt2 x hy
    omega
  have hch : AdjChain (JGraph L hL) (u :: (r1 ++ r2)) := by
    cases r2 with
    | nil => simpa using hch1
    | cons b r2' =>
      have hvb : (JGraph L hL).adj v b := hch2.1
      have hsplit : ∃ pre, u :: r1 = pre ++ [v] := by
        rcases list_eq_init_snoc (u :: r1) (by simp) with ⟨pre, hpre⟩
        rw [hlast1] at hpre
        exact ⟨pre, hpre⟩
      rcases hsplit with ⟨pre, hpre⟩
      have heq : u :: (r1 ++ b :: r2') = pre ++ [v] ++ b :: r2' := by
        calc u :: (r1 ++ b :: r2') = (u :: r1) ++ (b :: r2') := rfl
          _ = (pre ++ [v]) ++ (b :: r2') := by rw [hpre]
      rw [heq]
      exact adjChain_append (hpre ▸ hch1) hch2.2 hvb
  have hlast : (u :: (r1 ++ r2)).getLast (by simp) = w := by
    cases r2 with
    | nil =>
      simp only [List.append_nil]
      exact hlast1.trans (by simpa using hlast2)
    | cons b r2' =>
      have hne : b :: r2' ≠ [] := by simp
      have heq : u :: (r1 ++ b :: r2') = (u :: r1) ++ (b :: r2') := rfl
      calc (u :: (r1 ++ b :: r2')).getLast (by simp)
          = ((u :: r1) ++ (b :: r2')).getLast (by simp) := getLast_eq_of_eq heq _ _
        _ = (b :: r2').getLast hne := List.getLast_append_of_ne_nil _ hne
        _ = w := hlast2
  have hidx_lt : v.rank - u.rank < (u :: (r1 ++ r2)).length := by
    simp only [List.length_cons, List.length_append]; omega
  have hidx_eq : (u :: (r1 ++ r2))[v.rank - u.rank]'hidx_lt = v := by
    have heq : u :: (r1 ++ r2) = (u :: r1) ++ r2 := rfl
    have hlt1 : v.rank - u.rank < (u :: r1).length := by simp only [List.length_cons]; omega
    have hget1 : ((u :: r1) ++ r2)[v.rank - u.rank]'(by rw [← heq]; exact hidx_lt) =
                 (u :: r1)[v.rank - u.rank]'hlt1 := List.getElem_append_left hlt1
    have hlast_idx : (u :: r1)[r1.length]'(by simp) = (u :: r1).getLast (by simp) := by
      rw [List.getLast_eq_getElem]; simp
    have hr1_eq : v.rank - u.rank = r1.length := hlen1.symm
    calc (u :: (r1 ++ r2))[v.rank - u.rank]'hidx_lt
        = (u :: r1)[v.rank - u.rank]'hlt1 := hget1
      _ = (u :: r1)[r1.length]'(by simp) := by congr 1
      _ = v := hlast_idx.trans hlast1
  refine ⟨r1 ++ r2, hnd, hch, by simp [hlen1, hlen2]; omega, hlast, hidx_lt, hidx_eq⟩

/-- Reverse any `Nodup` `AdjChain` `u :: rest` ending at `w` with `v` at index `r`:
    gives a `Nodup` `AdjChain` `w :: rev_rest` ending at `u` with `v` at index `rest.length - r`! -/
theorem reverse_chain_with_mid {V : Type} {G : Graph V} {u v w : V} {rest : List V} {r : Nat}
    (hnd : (u :: rest).Nodup) (hch : AdjChain G (u :: rest))
    (hlast : (u :: rest).getLast (by simp) = w)
    (hr : r < (u :: rest).length) (hvat : (u :: rest)[r]'hr = v) :
    ∃ rev_rest : List V,
      (w :: rev_rest).Nodup ∧ AdjChain G (w :: rev_rest) ∧
      rev_rest.length = rest.length ∧
      (w :: rev_rest).getLast (by simp) = u ∧
      ∃ hr' : rest.length - r < (w :: rev_rest).length, (w :: rev_rest)[rest.length - r]'hr' = v := by
  have hrev_ne : (u :: rest).reverse ≠ [] := by simp
  have hrev_head : (u :: rest).reverse.head hrev_ne = w := by
    rw [List.head_reverse]; exact hlast
  cases hrev : (u :: rest).reverse with
  | nil => exact absurd hrev hrev_ne
  | cons hd tl =>
    have hhd : hd = w := by rw [← hrev_head]; simp [hrev]
    rw [hhd] at hrev
    have hnd_rev : (w :: tl).Nodup := by rw [← hrev]; exact nodup_reverse_of_nodup hnd
    have hch_rev : AdjChain G (w :: tl) := by rw [← hrev]; exact adjChain_reverse hch
    have hlen_rev : tl.length = rest.length := by
      have h := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons] at h
      omega
    have hlast_rev : (w :: tl).getLast (by simp) = u := by
      have h := List.getLast_reverse (l := u :: rest) (by simp)
      calc (w :: tl).getLast (by simp)
          = (u :: rest).reverse.getLast hrev_ne := getLast_eq_of_eq hrev.symm _ _
        _ = u := h
    have hr'_lt : rest.length - r < (w :: tl).length := by simp only [List.length_cons, hlen_rev]; omega
    have hget_rev : (w :: tl)[rest.length - r]'hr'_lt = v := by
      have h1 : (w :: tl)[rest.length - r]'hr'_lt =
                (u :: rest).reverse[rest.length - r]'(by rw [hrev]; exact hr'_lt) := by
        simp [hrev]
      rw [h1, List.getElem_reverse]
      have hidx : (u :: rest).length - 1 - (rest.length - r) = r := by
        simp only [List.length_cons] at hr ⊢; omega
      have heq_elem : (u :: rest)[(u :: rest).length - 1 - (rest.length - r)]'(by omega) =
                      (u :: rest)[r]'hr := by congr 1
      rw [heq_elem, hvat]
    exact ⟨tl, hnd_rev, hch_rev, hlen_rev, hlast_rev, hr'_lt, hget_rev⟩

/-- Reverse any `JUpPath` `u -> w` directly into a `Nodup` `AdjChain` `w :: rev_rest` ending at `u`. -/
theorem reverse_jUpPath {L : Nat} (hL : 4 ≤ L) {u w : JVert L} (h : JUpPath L u w) :
    ∃ rev_rest : List (JVert L),
      (w :: rev_rest).Nodup ∧ AdjChain (JGraph L hL) (w :: rev_rest) ∧
      rev_rest.length = w.rank - u.rank ∧
      (w :: rev_rest).getLast (by simp) = u := by
  rcases jUpPath_to_chain hL h with ⟨rest, hnd, hch, hlen, hlast, _, _⟩
  rcases reverse_chain_with_mid (r := 0) hnd hch hlast (by simp) rfl with
    ⟨rev_rest, hnd', hch', hlen', hlast', _, _⟩
  exact ⟨rev_rest, hnd', hch', by omega, hlast'⟩

/-! ## 4. Upfront Single-Site Word Reduction -/

/-- Exact net effect of reducing one word vertex `v`:
    - If `v = [j, w]` with `j ≠ 8`: moves `C v / 2` pebbles from `v` to `spine (j - 1)`.
    - If `v = [8, a]`: moves `2 * (C v / 4)` from `[8, a]` to `[7, a]` and `C v / 4` from `[7, a]` to `spine 6`,
      leaving `[7, a]` and all other vertices unchanged! -/
def redTarget {L : Nat} (hL : 4 ≤ L) : JVert L → JVert L
  | .spine j hj => .spine j hj
  | .word j hj7 hjD _ _ =>
    if j = 8 then JVert.spine 6 (by have := DParam_ge hL; have := hParam_ge hL; omega)
    else JVert.spine (j - 1) (by omega)

def redGroupSize {L : Nat} : JVert L → Nat
  | .spine _ _ => 1
  | .word j _ _ _ _ => if j = 8 then 4 else 2

theorem redTarget_spine_bounds {L : Nat} (hL : 4 ≤ L) {v : JVert L}
    (hw : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) :
    ∃ k hk, 6 ≤ k ∧ k ≤ DParam L - 2 ∧ redTarget hL v = JVert.spine k hk := by
  rcases hw with ⟨j, hj7, hjD, w, hlen, rfl⟩
  simp only [redTarget]
  have hD := DParam_ge hL; have hh := hParam_ge hL
  by_cases hj8 : j = 8
  · simp only [hj8, ite_true]; exact ⟨6, by omega, Nat.le_refl 6, by omega, rfl⟩
  · simp only [hj8, ite_false]; exact ⟨j - 1, by omega, by omega, by omega, rfl⟩

/-- Execute the legal reduction at a single word vertex `v`, changing ONLY `v` and `redTarget hL v`! -/
theorem reach_reduce_one_word {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) (v : JVert L)
    (hw : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) :
    let q := C v / redGroupSize v
    let s := redTarget hL v
    let C' : Board (JVert L) := fun x =>
      if x = v then C v % redGroupSize v
      else if x = s then C s + q
      else C x
    Reach (JGraph L hL) C C' := by
  rcases hw with ⟨j, hj7, hjD, w, hlen, rfl⟩
  have hD := DParam_ge hL; have hh := hParam_ge hL
  by_cases hj8 : j = 8
  · subst hj8
    have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
    cases hwl : w.letters with
    | nil => exact absurd hwl w.ne_nil
    | cons a t =>
      cases t with
      | cons _ _ => simp [hwl] at hlen1
      | nil =>
        have hweq : w = singleWord a := Word.ext hwl
        subst hweq
        let v8 : JVert L := JVert.word 8 hj7 hjD (singleWord a) hlen
        let v7 : JVert L := word7 hL a
        let p6 : JVert L := JVert.spine 6 (by omega)
        let q := C v8 / 4
        have hadj1 : (JGraph L hL).adj v8 v7 := by
          right
          exact JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen
        have hadj2 : (JGraph L hL).adj v7 p6 := by
          right
          exact JUp.spine_to_word 7 (Nat.le_refl 7) (by omega) (by omega)
            (singleWord a) (singleWord_len_le a _)
        have h1 : Reach (JGraph L hL) C (afterBatch C v8 v7 (2 * q)) :=
          reach_batchMove hadj1 (2 * q) (by omega)
        have hne87 : v7 ≠ v8 := fun h => by have hr := congrArg JVert.rank h; simp [v7, v8, word7, JVert.rank] at hr
        have h2 : Reach (JGraph L hL) (afterBatch C v8 v7 (2 * q))
            (afterBatch (afterBatch C v8 v7 (2 * q)) v7 p6 q) :=
          reach_batchMove hadj2 q (by simp [afterBatch, hne87])
        have hfin : afterBatch (afterBatch C v8 v7 (2 * q)) v7 p6 q =
            fun x => if x = v8 then C v8 % redGroupSize v8
                     else if x = redTarget hL v8 then C (redTarget hL v8) + C v8 / redGroupSize v8
                     else C x := by
          funext x
          have hne68 : p6 ≠ v8 := by intro h; simp only [p6, v8] at h; cases h
          have hne67 : p6 ≠ v7 := by intro h; simp only [p6, v7, word7] at h; cases h
          have hrg : redGroupSize v8 = 4 := rfl
          have hrt : redTarget hL v8 = p6 := rfl
          rw [hrg, hrt]
          simp only [afterBatch]
          by_cases hx8 : x = v8
          · subst hx8
            simp only [hne87.symm, hne68.symm, ite_true, ite_false]; omega
          · by_cases hx7 : x = v7
            · subst hx7
              simp only [hx8, hne67.symm, ite_true, ite_false]; omega
            · by_cases hx6 : x = p6
              · subst hx6
                simp only [hx8, hx7, ite_true, ite_false]; rfl
              · simp only [hx8, hx7, hx6, ite_false]
        dsimp only
        rw [← hfin]
        exact h1.trans h2
  · let vw : JVert L := JVert.word j hj7 hjD w hlen
    let pj : JVert L := JVert.spine (j - 1) (by omega)
    let q := C vw / 2
    have hadj : (JGraph L hL).adj vw pj :=
      Or.inr (JUp.spine_to_word j hj7 hjD hj8 w hlen)
    have h1 : Reach (JGraph L hL) C (afterBatch C vw pj q) :=
      reach_batchMove hadj q (by omega)
    have hfin : afterBatch C vw pj q =
        fun x => if x = vw then C vw % redGroupSize vw
                 else if x = redTarget hL vw then C (redTarget hL vw) + C vw / redGroupSize vw
                 else C x := by
      funext x
      have hrg : redGroupSize vw = 2 := by simp [redGroupSize, vw, hj8]
      have hrt : redTarget hL vw = pj := by simp [redTarget, vw, hj8, pj]
      rw [hrg, hrt]
      simp only [afterBatch]
      by_cases hxw : x = vw
      · subst hxw; simp only [ite_true]; omega
      · by_cases hxp : x = pj
        · subst hxp; simp only [hxw, ite_false, ite_true]; rfl
        · simp only [hxw, hxp, ite_false]
    dsimp only
    rw [← hfin]
    exact h1

/-- Bookkeeping spine weights: for ANY weight function `wt : JVert L → Nat` on spine vertices
    such that every `6 ≤ k ≤ D - 2` satisfies `2 * redGroupSize v ≤ wt (redTarget hL v)` (wait:
    for `U + V` we need `redGroupSize v ≤ wt (redTarget hL v)`, and for endpoint orientation we need
    `2 * redGroupSize v ≤ wt (redTarget hL v)`!), reducing ALL word vertices preserves the total
    potential inequality! Let's prove ONE single simultaneous reduction theorem capturing ALL THREE! -/
theorem initial_word_reduction {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) :
    ∃ C' : Board (JVert L),
      Reach (JGraph L hL) C C' ∧
      (∀ v ∈ allWordVerts L, C' v ≤ redGroupSize v - 1) ∧
      C' (p0 L) = C (p0 L) ∧
      C' (pD L) = C (pD L) ∧
      -- Exact residual word mass `r` satisfies `2 * r < 2 ^ h`
      2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L ∧
      -- (1) For every cut `0 < c < D`, `U(C', c) + V(C', c) ≥ mass C - r`
      (∀ (c : Nat) (_hc0 : 0 < c) (hcD : c < DParam L),
        mass (JGraph L hL) C ≤
          pathWeight C' (spineList 0 c (by omega)) +
          BipartiteBalance.total (finList (DParam L - c)) (fun i =>
            C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) +
          BipartiteBalance.total (allWordVerts L) C') ∧
      -- (2) Forward path weight: `pathWeight C' (p0..pD) ≥ C' p0 + 2 * (mass C - C' p0 - r)`
      (C' (p0 L) + 2 * mass (JGraph L hL) C ≤
        pathWeight C' (spineList 0 (DParam L) (by omega)) +
        2 * C' (p0 L) + 2 * BipartiteBalance.total (allWordVerts L) C') ∧
      -- (3) Reverse path weight: `pathWeight C' (pD..p0) ≥ C' pD + 2 * (mass C - C' pD - r)`
      (C' (pD L) + 2 * mass (JGraph L hL) C ≤
        pathWeight C' (spineList 0 (DParam L) (by omega)).reverse +
        2 * C' (pD L) + 2 * BipartiteBalance.total (allWordVerts L) C') := by
  have hD := DParam_ge hL; have hh := hParam_ge hL
  -- Helper: every element of `allWordVerts L` is a `JVert.word`
  have hall_word : ∀ v ∈ allWordVerts L, ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
    intro v hv
    unfold allWordVerts at hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨j, _, hm⟩
    split at hm
    · rw [mem_wordsAtRank_iff] at hm
      rcases hm with ⟨w, hlen, _, rfl⟩
      exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
    · cases hm
  -- Induct on any `Nodup` list `ws` of word vertices!
  -- Track the invariant: for any `ws`, we reach `C'` where:
  --  (a) `∀ v ∈ ws, C' v = C v % redGroupSize v`
  --  (b) `∀ v, v ∉ ws → (∀ j hj, v ≠ JVert.spine j hj) → C' v = C v`
  --  (c) `C' (p0 L) = C (p0 L)` and `C' (pD L) = C (pD L)`
  --  (d) for every spine weight `wt : Nat → Nat` with `wt 0` arbitrary and `∀ k, 6 ≤ k ≤ D-2 → alpha * 4 ≤ wt k ∧ alpha * 2 ≤ wt k`:
  --      actually even simpler: track the EXACT spine-addition invariant:
  --      `∀ (wt : JVert L → Nat), (∀ v ∈ ws, wt (redTarget hL v) ≥ a * redGroupSize v) →`
  --      `  ∑_{spine} C' * wt + a * ∑_{ws} C' ≥ ∑_{spine} C * wt + a * ∑_{ws} C`!
  -- WHOA!! LOOK HOW GENERAL AND ONE-LINE THAT INVARIANT IS!!
  have hreduce_list : ∀ (ws : List (JVert L)), ws.Nodup →
      (∀ v ∈ ws, ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen) →
      ∃ C' : Board (JVert L),
        Reach (JGraph L hL) C C' ∧
        (∀ v ∈ ws, C' v ≤ redGroupSize v - 1) ∧
        (∀ x, (∃ j hj7 hjD w hlen, x = JVert.word j hj7 hjD w hlen) → x ∉ ws → C' x = C x) ∧
        C' (p0 L) = C (p0 L) ∧
        C' (pD L) = C (pD L) ∧
        (∀ (a : Nat) (wt : JVert L → Nat),
          (∀ v ∈ ws, a * redGroupSize v ≤ wt (redTarget hL v)) →
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + a * BipartiteBalance.total ws C ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) + a * BipartiteBalance.total ws C') := by
    intro ws
    induction ws with
    | nil =>
      intro _ _
      refine ⟨C, Reach.refl C, ?_, fun _ _ _ => rfl, rfl, rfl, ?_⟩
      · intro _ h; cases h
      · intro a wt _; exact Nat.le_refl _
    | cons v rest ih =>
      intro hnd hwords
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hv_not, hrest_nd⟩
      have hv_word := hwords v (List.Mem.head rest)
      rcases ih hrest_nd (fun x hx => hwords x (List.Mem.tail v hx)) with
        ⟨C₁, hr1, hres1, hkeep1, hp0_1, hpD_1, hinv1⟩
      have hC1v : C₁ v = C v := hkeep1 v hv_word hv_not
      let q := C₁ v / redGroupSize v
      let s := redTarget hL v
      let C₂ : Board (JVert L) := fun x =>
        if x = v then C₁ v % redGroupSize v
        else if x = s then C₁ s + q
        else C₁ x
      have hr2 : Reach (JGraph L hL) C₁ C₂ := reach_reduce_one_word hL C₁ v hv_word
      rcases redTarget_spine_bounds hL hv_word with ⟨ks, hks, hks6, hksD, hs_eq0⟩
      have hs_eq : s = JVert.spine ks hks := hs_eq0
      have hs_in_spine : s ∈ allSpineVerts L := by
        unfold allSpineVerts
        rw [List.mem_map]
        exact ⟨⟨ks, by omega⟩, mem_finList _, hs_eq.symm⟩
      have hne_sv : s ≠ v := by
        rcases hv_word with ⟨_, _, _, _, _, rfl⟩
        rw [hs_eq]; intro h; cases h
      have hne_p0_v : p0 L ≠ v := by rcases hv_word with ⟨_, _, _, _, _, rfl⟩; intro h; cases h
      have hne_pD_v : pD L ≠ v := by rcases hv_word with ⟨_, _, _, _, _, rfl⟩; intro h; cases h
      have hne_p0_s : p0 L ≠ s := by rw [hs_eq]; intro h; cases h; omega
      have hne_pD_s : pD L ≠ s := by rw [hs_eq]; intro h; cases h; omega
      have hrg_pos : 1 ≤ redGroupSize v := by
        rcases hv_word with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      refine ⟨C₂, hr1.trans hr2, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head =>
          simp only [C₂, ite_true]
          have hmod := Nat.mod_lt (C₁ v) (by omega : 0 < redGroupSize v)
          omega
        | tail _ hxm =>
          have hxv : x ≠ v := fun h => hv_not (h ▸ hxm)
          have hxs : x ≠ s := by
            rcases hwords x (List.Mem.tail v hxm) with ⟨_, _, _, _, _, rfl⟩
            rw [hs_eq]; intro h; cases h
          simp only [C₂, hxv, hxs, ite_false]
          exact hres1 x hxm
      · intro x hx_word hx_not
        have hxv : x ≠ v := fun h => hx_not (h ▸ List.Mem.head rest)
        have hx_rest : x ∉ rest := fun h => hx_not (List.Mem.tail v h)
        have hxs : x ≠ s := by
          rcases hx_word with ⟨_, _, _, _, _, rfl⟩
          rw [hs_eq]; intro h; cases h
        simp only [C₂, hxv, hxs, ite_false]
        exact hkeep1 x hx_word hx_rest
      · simp only [C₂, hne_p0_v, hne_p0_s, ite_false]; exact hp0_1
      · simp only [C₂, hne_pD_v, hne_pD_s, ite_false]; exact hpD_1
      · intro a wt hwt
        have h1 := hinv1 a wt (fun x hx => hwt x (List.Mem.tail v hx))
        have hwt_v := hwt v (List.Mem.head rest)
        -- Compare spine sum on C₂ vs C₁: increases by `q * wt s`!
        have hspine_diff : BipartiteBalance.total (allSpineVerts L) (fun x => C₂ x * wt x) =
            BipartiteBalance.total (allSpineVerts L) (fun x => C₁ x * wt x) + q * wt s := by
          have hsp : BipartiteBalance.total (allSpineVerts L) (fun x => C₂ x * wt x) =
              BipartiteBalance.total (allSpineVerts L) (fun x => C₁ x * wt x + (if x = s then q * wt s else 0)) := by
            apply total_congr; intro x hx
            have hxv : x ≠ v := by
              unfold allSpineVerts at hx; rw [List.mem_map] at hx
              rcases hx with ⟨_, _, rfl⟩
              rcases hv_word with ⟨_, _, _, _, _, rfl⟩
              intro h; cases h
            by_cases hxs : x = s
            · subst hxs; simp only [C₂, hxv, ite_false, ite_true, Nat.add_mul]
            · simp only [C₂, hxv, hxs, ite_false, Nat.add_zero]
          rw [hsp, total_add_fn, total_ite_eq (allSpineVerts_nodup L) hs_in_spine]
        -- On `rest`, `C₂ x = C₁ x`
        have hrest_eq : BipartiteBalance.total rest C₂ = BipartiteBalance.total rest C₁ := by
          apply total_congr; intro x hx
          have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
          have hxs : x ≠ s := by
            rcases hwords x (List.Mem.tail v hx) with ⟨_, _, _, _, _, rfl⟩
            rw [hs_eq]; intro h; cases h
          simp only [C₂, hxv, hxs, ite_false]
        -- At `v`, `C₁ v = redGroupSize v * q + C₂ v`
        have hdiv_mod : redGroupSize v * q + C₂ v = C₁ v := by
          simp only [C₂, ite_true, q]
          exact Nat.div_add_mod (C₁ v) (redGroupSize v)
        have hgain : a * (redGroupSize v * q) ≤ q * wt s := by
          calc a * (redGroupSize v * q) = (a * redGroupSize v) * q := (Nat.mul_assoc _ _ _).symm
            _ ≤ wt s * q := Nat.mul_le_mul_right q hwt_v
            _ = q * wt s := Nat.mul_comm _ _
        rw [total_cons, total_cons, Nat.mul_add, Nat.mul_add, hspine_diff, hrest_eq]
        rw [← hC1v, ← hdiv_mod, Nat.mul_add]
        omega
  -- Instantiate `hreduce_list` on `allWordVerts L`!
  rcases hreduce_list (allWordVerts L) (allWordVerts_nodup L) hall_word with
    ⟨C', hr, hres, _, hp0, hpD, hinv⟩
  -- Bound `2 * r < 2 ^ hParam L`
  have hr_le3 : BipartiteBalance.total (allWordVerts L) C' ≤ 3 * (allWordVerts L).length := by
    have h1 : BipartiteBalance.total (allWordVerts L) C' ≤ BipartiteBalance.total (allWordVerts L) (fun _ => 3 * 1) := by
      apply total_le_total; intro v hv
      have hrv := hres v hv
      rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
      simp only [redGroupSize] at hrv
      split at hrv <;> omega
    rw [total_scale_left, total_const_one] at h1
    exact h1
  have hr_bound : 2 * BipartiteBalance.total (allWordVerts L) C' < 2 ^ hParam L := by
    have hlen := allWordVerts_length_le hL
    have hsb := size_bound_one hL
    have h1 : 2 * BipartiteBalance.total (allWordVerts L) C' ≤ 6 * (DParam L * (mParam L) ^ (mParam L + 1)) := by omega
    rw [← Nat.mul_assoc] at h1
    omega
  -- Helper: `mass (JGraph L hL) C = total (allSpineVerts L) C + total (allWordVerts L) C`
  have hmass_split : mass (JGraph L hL) C =
      BipartiteBalance.total (allSpineVerts L) C + BipartiteBalance.total (allWordVerts L) C :=
    total_append (allSpineVerts L) (allWordVerts L) C
  -- Helper: sum over `allSpineVerts L` equals sum over `finList (DParam L + 1)`
  have hspine_fin : ∀ (f : JVert L → Nat),
      BipartiteBalance.total (allSpineVerts L) f =
      BipartiteBalance.total (finList (DParam L + 1)) (fun i => f (JVert.spine i.val (by omega))) := fun f =>
    total_map (finList (DParam L + 1)) (fun i => JVert.spine i.val (by omega)) f
  -- Helper: splitting `finList (D + 1)` at cut `c` (`0 < c < D`)
  have hfin_split : ∀ (c : Nat) (hc : c < DParam L) (f : Nat → Nat),
      BipartiteBalance.total (finList (DParam L + 1)) (fun i => f i.val) =
      BipartiteBalance.total (finList (c + 1)) (fun i => f i.val) +
      BipartiteBalance.total (finList (DParam L - c)) (fun i => f (c + 1 + i.val)) := by
    intro c hc f
    have aux : ∀ (n m : Nat),
        BipartiteBalance.total (finList (n + m)) (fun i => f i.val) =
        BipartiteBalance.total (finList n) (fun i => f i.val) +
        BipartiteBalance.total (finList m) (fun i => f (n + i.val)) := by
      intro n m
      induction m with
      | zero => simp [finList]
      | succ k ih =>
        have hstep : BipartiteBalance.total (finList ((n + k) + 1)) (fun i => f i.val) =
            BipartiteBalance.total (finList (n + k)) (fun i => f i.val) + f (n + k) := by
          simp [finList, total_append, total_map]
        have hstepR : BipartiteBalance.total (finList (k + 1)) (fun i => f (n + i.val)) =
            BipartiteBalance.total (finList k) (fun i => f (n + i.val)) + f (n + k) := by
          simp [finList, total_append, total_map]
        rw [total_finList_cast (by omega : n + (k + 1) = (n + k) + 1), hstep, ih, hstepR, Nat.add_assoc]
    rw [total_finList_cast (by omega : DParam L + 1 = (c + 1) + (DParam L - c)), aux (c + 1) (DParam L - c)]
  refine ⟨C', hr, hres, hp0, hpD, hr_bound, ?_, ?_, ?_⟩
  · -- (1) Cut inequality for any `0 < c < D`
    intro c hc0 hcD
    let wt : JVert L → Nat := fun s =>
      if s.rank ≤ c then 2 ^ s.rank else 2 ^ (DParam L - s.rank)
    have hwt_ok : ∀ v ∈ allWordVerts L, 1 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases redTarget_spine_bounds hL (hall_word v hv) with ⟨ks, hks, hks6, hksD, hs_eq⟩
      rw [hs_eq]
      have hrg4 : redGroupSize v ≤ 4 := by
        rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      simp only [wt, JVert.rank]
      by_cases hkc : ks ≤ c
      · simp only [hkc, ite_true]
        have h64 : 2 ^ 6 ≤ 2 ^ ks := Nat.pow_le_pow_right (by omega) hks6
        have h6 : 2 ^ 6 = 64 := rfl
        omega
      · simp only [hkc, ite_false]
        have h4 : 2 ^ 2 ≤ 2 ^ (DParam L - ks) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ 2 = 4 := rfl
        omega
    have hinv1 := hinv 1 wt hwt_ok
    rw [Nat.one_mul, Nat.one_mul] at hinv1
    have hC_le : BipartiteBalance.total (allSpineVerts L) C ≤ BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) := by
      apply total_le_total; intro s _
      have hwt1 : 1 ≤ wt s := by simp only [wt]; split <;> exact two_pow_pos _
      calc C s = C s * 1 := (Nat.mul_one _).symm
        _ ≤ C s * wt s := Nat.mul_le_mul_left _ hwt1
    have hC'_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 c (by omega)) +
        BipartiteBalance.total (finList (DParam L - c)) (fun i =>
          C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) := by
      rw [hspine_fin]
      have hf := hfin_split c hcD (fun k =>
        if h : k ≤ DParam L then C' (JVert.spine k h) * wt (JVert.spine k h) else 0)
      have hL : BipartiteBalance.total (finList (DParam L + 1)) (fun i => C' (JVert.spine i.val (by omega)) * wt (JVert.spine i.val (by omega))) =
          BipartiteBalance.total (finList (DParam L + 1)) (fun i =>
            if h : i.val ≤ DParam L then C' (JVert.spine i.val h) * wt (JVert.spine i.val h) else 0) := by
        apply total_congr; intro i _; have hi : i.val ≤ DParam L := by omega
        simp only [hi, dite_true]
      rw [hL, hf, pathWeight_spineList]
      congr 1
      · apply total_congr; intro i _
        have hi : i.val ≤ DParam L := by omega
        have hic : i.val ≤ c := by omega
        simp only [hi, dite_true, wt, JVert.rank, hic, ite_true, Nat.zero_add]
      · apply total_congr; intro i _
        have hi : c + 1 + i.val ≤ DParam L := by omega
        have hic : ¬ (c + 1 + i.val ≤ c) := by omega
        simp only [hi, dite_true, wt, JVert.rank, hic, ite_false]
    rw [hC'_eq] at hinv1
    rw [hmass_split]
    omega
  · -- (2) Forward path weight inequality
    let wt : JVert L → Nat := fun s => 2 ^ s.rank
    have hwt_ok : ∀ v ∈ allWordVerts L, 2 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases redTarget_spine_bounds hL (hall_word v hv) with ⟨ks, hks, hks6, _, hs_eq⟩
      rw [hs_eq]
      have hrg4 : redGroupSize v ≤ 4 := by
        rcases hall_word v hv with ⟨j, _, _, _, _, rfl⟩
        simp only [redGroupSize]; split <;> omega
      simp only [wt, JVert.rank]
      have h64 : 2 ^ 6 ≤ 2 ^ ks := Nat.pow_le_pow_right (by omega) hks6
      have h6 : 2 ^ 6 = 64 := rfl
      omega
    have hinv2 := hinv 2 wt hwt_ok
    -- On `allSpineVerts L`, `C p0 * 1 + ∑_{j≥1} C p_j * 2^j ≥ C p0 + 2 * (∑_{all spine} C - C p0)`
    -- i.e. `C p0 + 2 * ∑_{all spine} C ≤ ∑_{all spine} C * 2^rank + 2 * C p0`!
    have hsp_lb : C (p0 L) + 2 * BipartiteBalance.total (allSpineVerts L) C ≤
        BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + 2 * C (p0 L) := by
      have h1 : BipartiteBalance.total (allSpineVerts L) (fun s => 2 * C s) ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s + (if s = p0 L then C (p0 L) else 0)) := by
        apply total_le_total; intro s _
        by_cases hs : s = p0 L
        · subst hs; simp only [ite_true, wt, p0, JVert.rank, Nat.pow_zero, Nat.mul_one]; omega
        · simp only [hs, ite_false, Nat.add_zero, wt]
          have hr1 : 1 ≤ s.rank := by
            cases s with
            | spine j hj =>
              by_cases hj0 : j = 0
              · subst hj0; exact absurd rfl hs
              · simp only [JVert.rank]; omega
            | word j hj7 _ _ _ => simp only [JVert.rank]; omega
          have h2 : 2 ≤ 2 ^ s.rank := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hr1; simpa using this
          calc 2 * C s = C s * 2 := Nat.mul_comm _ _
            _ ≤ C s * 2 ^ s.rank := Nat.mul_le_mul_left _ h2
      rw [total_scale_left, total_add_fn, total_ite_eq (allSpineVerts_nodup L) (by
        unfold allSpineVerts; rw [List.mem_map]; exact ⟨⟨0, by omega⟩, mem_finList _, rfl⟩)] at h1
      omega
    have hpw_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 (DParam L) (by omega)) := by
      rw [hspine_fin, pathWeight_spineList]
      apply total_congr; intro i _
      simp only [wt, JVert.rank, Nat.zero_add]
    rw [hpw_eq] at hinv2
    rw [hmass_split, Nat.mul_add, hp0]
    omega
  · -- (3) Reverse path weight inequality
    let wt : JVert L → Nat := fun s => 2 ^ (DParam L - s.rank)
    have hwt_ok : ∀ v ∈ allWordVerts L, 2 * redGroupSize v ≤ wt (redTarget hL v) := by
      intro v hv
      rcases hall_word v hv with ⟨j, hj7, hjD, w, hlen, rfl⟩
      by_cases hj8 : j = 8
      · subst hj8
        have hrt : redTarget hL (JVert.word 8 hj7 hjD w hlen) = JVert.spine 6 (by omega) := rfl
        have hrg : redGroupSize (JVert.word 8 hj7 hjD w hlen) = 4 := rfl
        rw [hrt, hrg]
        simp only [wt, JVert.rank]
        have h64 : 2 ^ 6 ≤ 2 ^ (DParam L - 6) := Nat.pow_le_pow_right (by omega) (by omega)
        have h6 : 2 ^ 6 = 64 := rfl
        omega
      · have hrt : redTarget hL (JVert.word j hj7 hjD w hlen) = JVert.spine (j - 1) (by omega) := by
          simp [redTarget, hj8]
        have hrg : redGroupSize (JVert.word j hj7 hjD w hlen) = 2 := by
          simp [redGroupSize, hj8]
        rw [hrt, hrg]
        simp only [wt, JVert.rank]
        have h4 : 2 ^ 2 ≤ 2 ^ (DParam L - (j - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ 2 = 4 := rfl
        omega
    have hinv3 := hinv 2 wt hwt_ok
    have hsp_lb : C (pD L) + 2 * BipartiteBalance.total (allSpineVerts L) C ≤
        BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s) + 2 * C (pD L) := by
      have h1 : BipartiteBalance.total (allSpineVerts L) (fun s => 2 * C s) ≤
          BipartiteBalance.total (allSpineVerts L) (fun s => C s * wt s + (if s = pD L then C (pD L) else 0)) := by
        apply total_le_total; intro s hs_mem
        by_cases hs : s = pD L
        · subst hs; simp only [ite_true, wt, pD, JVert.rank, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; omega
        · simp only [hs, ite_false, Nat.add_zero, wt]
          have hr_lt : s.rank < DParam L := by
            unfold allSpineVerts at hs_mem; rw [List.mem_map] at hs_mem
            rcases hs_mem with ⟨j, _, rfl⟩
            simp only [JVert.rank]
            by_cases hjeq : j.val = DParam L
            · exfalso; apply hs; unfold pD; exact JVert.spine_eq_cast hjeq
            · have := j.isLt; omega
          have h2 : 2 ≤ 2 ^ (DParam L - s.rank) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ DParam L - s.rank)
            simpa using this
          calc 2 * C s = C s * 2 := Nat.mul_comm _ _
            _ ≤ C s * 2 ^ (DParam L - s.rank) := Nat.mul_le_mul_left _ h2
      rw [total_scale_left, total_add_fn, total_ite_eq (allSpineVerts_nodup L) (by
        unfold allSpineVerts; rw [List.mem_map]; exact ⟨⟨DParam L, by omega⟩, mem_finList _, rfl⟩)] at h1
      omega
    have hpw_eq : BipartiteBalance.total (allSpineVerts L) (fun s => C' s * wt s) =
        pathWeight C' (spineList 0 (DParam L) (by omega)).reverse := by
      rw [hspine_fin, pathWeight_spineList_reverse]
      apply total_congr; intro i _
      simp only [wt, JVert.rank, Nat.zero_add]
    rw [hpw_eq] at hinv3
    rw [hmass_split, Nat.mul_add, hpD]
    omega

/-! ## 5. All Target Cases and Exact Factor Price `π(J(L)) = 2^D` -/

/-- Unified internal target solver: if `C'` satisfies the cut inequality at `c` (`0 < c < D`)
    with `mass C = F` and `2 * r < 2^h`, and `2^(c + e) + 2^(D - c + e) ≤ F - r`, then `C'` can deliver
    at least `2^e` pebbles to `p_c`! -/
theorem reach_spine_hub {L : Nat} (hL : 4 ≤ L) {C' : Board (JVert L)} {c e r : Nat}
    (hc0 : 0 < c) (hcD : c < DParam L)
    (hcut : FParam L ≤ pathWeight C' (spineList 0 c (by omega)) +
            BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val))) + r)
    (hgap : 2 ^ (c + e) + 2 ^ (DParam L - c + e) ≤ FParam L - r) :
    ∃ D', Reach (JGraph L hL) C' D' ∧ 2 ^ e ≤ D' (JVert.spine c (by omega)) := by
  let U := pathWeight C' (spineList 0 c (by omega))
  let V := BipartiteBalance.total (finList (DParam L - c)) (fun i =>
    C' (JVert.spine (c + 1 + i.val) (by omega)) * 2 ^ (DParam L - (c + 1 + i.val)))
  by_cases hU : 2 ^ (c + e) ≤ U
  · -- Push from `p_0` up to `p_c`
    have hsp : spineList (L := L) 0 c (by omega) = p0 L :: (spineList (L := L) 0 c (by omega)).tail := by
      cases c with | zero => omega | succ _ => rfl
    rcases path_push (spineList (L := L) 0 c (by omega)).tail (p0 L) C'
        (by rw [← hsp]; exact spineList_nodup 0 c (by omega))
        (by rw [← hsp]; exact spineList_adjChain hL 0 c (by omega)) with ⟨D', hr, _, hdel⟩
    have hlen : (spineList (L := L) 0 c (by omega)).tail.length = c := by
      have h := spineList_length (L := L) 0 c (by omega)
      rw [hsp, List.length_cons] at h; omega
    have hlast : (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp) = JVert.spine c (by omega) := by
      calc (p0 L :: (spineList (L := L) 0 c (by omega)).tail).getLast (by simp)
          = (spineList (L := L) 0 c (by omega)).getLast (by cases c <;> simp [spineList]) :=
              getLast_eq_of_eq hsp.symm _ _
        _ = JVert.spine (0 + c) (by omega) := spineList_last 0 c (by omega)
        _ = JVert.spine c (by omega) := JVert.spine_eq_cast (Nat.zero_add c)
    rw [hlen, hlast, ← hsp] at hdel
    have hpos : 0 < 2 ^ c := two_pow_pos c
    have hdiv : 2 ^ e ≤ U / 2 ^ c := by
      rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e c]; exact hU
    exact ⟨D', hr, Nat.le_trans hdiv hdel⟩
  · -- Then `2 ^ (D - c + e) ≤ V`, so push from `p_D` down to `p_c`!
    have hV : 2 ^ (DParam L - c + e) ≤ V := by omega
    let revL := (spineList (L := L) c (DParam L - c) (by omega)).reverse
    have hrev_ne : revL ≠ [] := by
      intro h; have hl := congrArg List.length h
      rw [List.length_reverse, spineList_length] at hl; simp at hl
    cases hrev_eq : revL with
    | nil => exact absurd hrev_eq hrev_ne
    | cons hd tl =>
      have hnd : (hd :: tl).Nodup := by
        rw [← hrev_eq]; exact nodup_reverse_of_nodup (spineList_nodup c (DParam L - c) (by omega))
      have hch : AdjChain (JGraph L hL) (hd :: tl) := by
        rw [← hrev_eq]; exact adjChain_reverse (spineList_adjChain hL c (DParam L - c) (by omega))
      rcases path_push tl hd C' hnd hch with ⟨D', hr, _, hdel⟩
      have hlen : tl.length = DParam L - c := by
        have h := congrArg List.length hrev_eq
        simp only [revL, List.length_reverse, spineList_length, List.length_cons] at h; omega
      have hlast : (hd :: tl).getLast (by simp) = JVert.spine c (by omega) := by
        have h := List.getLast_reverse (l := spineList (L := L) c (DParam L - c) (by omega)) hrev_ne
        calc (hd :: tl).getLast (by simp)
            = revL.getLast hrev_ne := getLast_eq_of_eq hrev_eq.symm _ _
          _ = (spineList (L := L) c (DParam L - c) (by omega)).head _ := h
          _ = JVert.spine c (by omega) := spineList_head c (DParam L - c) (by omega)
      rw [hlen, hlast, ← hrev_eq] at hdel
      have hV_le_pw : V ≤ pathWeight C' revL := by
        simp only [revL, pathWeight_spineList_reverse]
        have hle : BipartiteBalance.total (finList (DParam L - c)) (fun i =>
              C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) ≤
            BipartiteBalance.total (finList (DParam L - c + 1)) (fun j =>
              C' (JVert.spine (c + j.val) (by omega)) * 2 ^ (DParam L - c - j.val)) := by
          rw [total_finList_head_split (DParam L - c)]
          exact Nat.le_add_left _ _
        have hVeq : V = BipartiteBalance.total (finList (DParam L - c)) (fun i =>
            C' (JVert.spine (c + (i.val + 1)) (by omega)) * 2 ^ (DParam L - c - (i.val + 1))) := by
          apply total_congr; intro i _
          have h2 : DParam L - (c + 1 + i.val) = DParam L - c - (i.val + 1) := by omega
          rw [h2]; congr 2; exact JVert.spine_eq_cast (by omega)
        rw [hVeq]; exact hle
      have hpos : 0 < 2 ^ (DParam L - c) := two_pow_pos _
      have hdiv : 2 ^ e ≤ pathWeight C' revL / 2 ^ (DParam L - c) := by
        rw [Nat.le_div_iff_mul_le hpos, ← Nat.pow_add, Nat.add_comm e (DParam L - c)]
        exact Nat.le_trans hV hV_le_pw
      exact ⟨D', hr, Nat.le_trans hdiv hdel⟩

/-- Dominant-rank lemma for forward endpoint: if `f : Fin h → Nat` vanishes for `j < 7`, then there exists
    `j₀` with `7 ≤ j₀ < h` such that `64 * (∑_{j < h} f j) ≤ 2 ^ j₀ * f j₀`! -/
theorem dominant_rank_exists {h : Nat} (hh : 8 ≤ h) (f : Nat → Nat)
    (hlow : ∀ j, j < 7 → f j = 0) :
    ∃ j₀, 7 ≤ j₀ ∧ j₀ < h ∧
      64 * BipartiteBalance.total (finList h) (fun i => f i.val) ≤ 2 ^ j₀ * f j₀ := by
  -- Find `j₀ ∈ [7, h - 1]` maximizing `g j = 2 ^ j * f j`
  have hmax : ∀ (n : Nat), 8 ≤ n →
      ∃ j₀, 7 ≤ j₀ ∧ j₀ < n ∧ ∀ j, j < n → 2 ^ j * f j ≤ 2 ^ j₀ * f j₀ := by
    intro n
    induction n with
    | zero => intro h8; omega
    | succ k ih =>
      intro hk
      by_cases hk8 : k = 7
      · subst hk8
        refine ⟨7, Nat.le_refl 7, by omega, ?_⟩
        intro j hj
        by_cases hj7 : j < 7
        · rw [hlow j hj7, Nat.mul_zero]; exact Nat.zero_le _
        · have : j = 7 := by omega
          subst this; exact Nat.le_refl _
      · rcases ih (by omega) with ⟨j₁, hj7, hjk, hmax1⟩
        by_cases hcmp : 2 ^ j₁ * f j₁ ≤ 2 ^ k * f k
        · refine ⟨k, by omega, by omega, ?_⟩
          intro j hj
          by_cases hjk' : j < k
          · exact Nat.le_trans (hmax1 j hjk') hcmp
          · have : j = k := by omega
            subst this; exact Nat.le_refl _
        · refine ⟨j₁, hj7, by omega, ?_⟩
          intro j hj
          by_cases hjk' : j < k
          · exact hmax1 j hjk'
          · have : j = k := by omega
            subst this; omega
  rcases hmax h hh with ⟨j₀, hj7, hjh, hmax_all⟩
  refine ⟨j₀, hj7, hjh, ?_⟩
  let M := 2 ^ j₀ * f j₀
  -- Multiply `∑ f j` by `2 ^ h`: each term `j ≥ 7` has `2^h * f j = 2^(h - j) * (2^j * f j) ≤ 2^(h - j) * M`
  -- and `∑_{j=7}^{h-1} 2^(h - j) ≤ 2^(h - 6)`, so `2^h * ∑ f j ≤ 2^(h - 6) * M`, cancel `2^(h - 6)`!
  have hsum_pow : BipartiteBalance.total (finList h) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) ≤ 2 ^ (h - 6) := by
    -- By induction on `n ≤ h`: `∑_{7 ≤ j < n} 2^(h - j) ≤ 2^(h - 6) - 2^(h + 1 - n)`
    have haux : ∀ n, 7 ≤ n → n ≤ h →
        BipartiteBalance.total (finList n) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) + 2 ^ (h + 1 - n) ≤
        2 ^ (h - 6) := by
      intro n
      induction n with
      | zero => intro h7; omega
      | succ k ih =>
        intro hk7 hkh
        by_cases hk : k = 6
        · subst hk
          have h0 : BipartiteBalance.total (finList 7) (fun i => if 7 ≤ i.val then 2 ^ (h - i.val) else 0) = 0 := by
            apply total_eq_zero_of_all_zero; intro i _
            have : ¬ (7 ≤ i.val) := by have := i.isLt; omega
            simp [this]
          rw [h0, Nat.zero_add]
          have : h + 1 - 7 = h - 6 := by omega
          rw [this]
        · simp only [finList, total_append, total_map, total_cons, total_nil, Nat.add_zero,
                     Fin.val_castSucc, Fin.val_last]
          have hk_ge7 : 7 ≤ k := by omega
          simp only [hk_ge7, ite_true]
          have hprev := ih hk_ge7 (by omega)
          have hpow : 2 ^ (h - k) + 2 ^ (h + 1 - (k + 1)) = 2 ^ (h + 1 - k) := by
            have h1 : h + 1 - (k + 1) = h - k := by omega
            have h2 : h + 1 - k = (h - k) + 1 := by omega
            rw [h1, h2, Nat.pow_succ]; omega
          omega
    have hsum_le := haux h (by omega) (Nat.le_refl h)
    exact Nat.le_trans (Nat.le_add_right _ _) hsum_le
  have hmul_sum : 2 ^ h * BipartiteBalance.total (finList h) (fun i => f i.val) ≤ 2 ^ (h - 6) * M := by
    rw [← total_scale_left]
    have h1 : BipartiteBalance.total (finList h) (fun i => 2 ^ h * f i.val) ≤
              BipartiteBalance.total (finList h) (fun i => (if 7 ≤ i.val then 2 ^ (h - i.val) else 0) * M) := by
      apply total_le_total; intro i _
      by_cases hi7 : 7 ≤ i.val
      · simp only [hi7, ite_true]
        have hsplit : 2 ^ h = 2 ^ (h - i.val) * 2 ^ i.val := by
          rw [← Nat.pow_add]; congr 1; have := i.isLt; omega
        rw [hsplit, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hmax_all i.val i.isLt)
      · simp only [hi7, ite_false, Nat.zero_mul]
        rw [hlow i.val (by omega), Nat.mul_zero]
    rw [total_scale_right] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right M hsum_pow)
  have h2h : 2 ^ h = 2 ^ (h - 6) * 64 := by
    have h6 : 64 = 2 ^ 6 := rfl
    rw [h6, ← Nat.pow_add]; congr 1; omega
  rw [h2h, Nat.mul_assoc] at hmul_sum
  exact Nat.le_of_mul_le_mul_left hmul_sum (two_pow_pos (h - 6))

/-- Main Factor Upper Bound: every configuration of exact mass `F = 2^D` on `J(L)`
    solves every target `t : JVert L`! -/
theorem factor_upper_exact {L : Nat} (hL : 4 ≤ L) (C : Board (JVert L)) (t : JVert L)
    (hmass : mass (JGraph L hL) C = FParam L) : Solves (JGraph L hL) C t := by
  have hD := DParam_ge hL; have hh := hParam_ge hL; have hm := mParam_ge_eight hL
  rcases initial_word_reduction hL C with ⟨C', hr, hres, _, _, hr_lt, hcut, hfwd, hrev⟩
  let r := BipartiteBalance.total (allWordVerts L) C'
  have hr_2h : 2 * r < 2 ^ hParam L := hr_lt
  -- Note: it suffices to show `Solves (JGraph L hL) C' t`, since `hr : Reach C C'`!
  suffices hsolve' : Solves (JGraph L hL) C' t by
    rcases hsolve' with ⟨C_fin, hr_fin, ht_fin⟩
    exact ⟨C_fin, hr.trans hr_fin, ht_fin⟩
  -- Helper: `2 ^ hParam L ≤ FParam L / 8` (in fact `2^h * 8 ≤ 2^D` since `D ≥ 11h`)
  have hF_big : 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) + r ≤ FParam L := by
    have hpow1 : FParam L = 2 * 2 ^ (DParam L - 1) := two_pow_pred_double (by omega)
    have hpow4 : 2 ^ (DParam L - 1) = 8 * 2 ^ (DParam L - 4) := by
      have heq : DParam L - 1 = (DParam L - 4) + 3 := by omega
      rw [heq, Nat.pow_add, Nat.mul_comm]
    have hhr : 2 ^ hParam L ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  cases t with
  | word j hj7 hjD w hlen =>
    -- Internal word target `[j, w]`!
    by_cases hj8 : j = 8
    · -- Rank-8 word `[8, a]`: deliver `4 = 2^2` pebbles to `p_6`, then `p_6 -> [7, a] -> [8, a]`!
      subst hj8
      have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
      cases hwl : w.letters with
      | nil => exact absurd hwl w.ne_nil
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [hwl] at hlen1
        | nil =>
          have hweq : w = singleWord a := Word.ext hwl
          subst hweq
          have hgap8 : 2 ^ (6 + 2) + 2 ^ (DParam L - 6 + 2) ≤ FParam L - r := by
            have h1 : 2 ^ (6 + 2) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ (DParam L - 6 + 2) = 2 ^ (DParam L - 4) := by congr 1; omega
            have h3 : 2 ^ (DParam L - 4) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rcases reach_spine_hub hL (c := 6) (e := 2) (by omega) (by omega)
              (hmass ▸ hcut 6 (by omega) (by omega)) hgap8 with ⟨D₁, hr1, hp6⟩
          -- Push 4 pebbles from `p_6` along `[p_6, [7, a], [8, a]]`!
          let v6 : JVert L := JVert.spine 6 (by omega)
          let v7 : JVert L := word7 hL a
          let v8 : JVert L := JVert.word 8 hj7 hjD (singleWord a) hlen
          have hadj1 : (JGraph L hL).adj v6 v7 :=
            Or.inl (JUp.spine_to_word 7 (Nat.le_refl 7) (by omega) (by omega) (singleWord a) (singleWord_len_le a _))
          have hadj2 : (JGraph L hL).adj v7 v8 :=
            Or.inl (JUp.word_repeat 7 (Nat.le_refl 7) hjD (singleWord a) (singleWord_len_le a _) hlen)
          have hne67 : v6 ≠ v7 := by intro h; simp only [v6, v7, word7] at h; cases h
          have hne68 : v6 ≠ v8 := by intro h; simp only [v6, v8] at h; cases h
          have hne78 : v7 ≠ v8 := by
            intro h; have hr := congrArg JVert.rank h; simp [v7, v8, word7, JVert.rank] at hr
          have hnd : ([v6, v7, v8]).Nodup := by simp [hne67, hne68, hne78]
          have hch : AdjChain (JGraph L hL) [v6, v7, v8] := ⟨hadj1, hadj2, trivial⟩
          rcases path_push [v7, v8] v6 D₁ hnd hch with ⟨D₂, hr2, _, hdel⟩
          simp only [List.length_cons, List.length_nil, pathWeight] at hdel
          have hgetLast : ([v6, v7, v8]).getLast (by simp) = v8 := rfl
          rw [hgetLast] at hdel
          have hp6' : 4 ≤ D₁ v6 := hp6
          have hwin : 1 ≤ D₂ v8 := by omega
          exact ⟨D₂, hr1.trans hr2, hwin⟩
    · -- Word target `[j, w]` with `j ≠ 8`: deliver `2 = 2^1` pebbles to `p_{j-1}`, then 1 step!
      have hc0 : 0 < j - 1 := by omega
      have hcD : j - 1 < DParam L := by omega
      have hgap : 2 ^ ((j - 1) + 1) + 2 ^ (DParam L - (j - 1) + 1) ≤ FParam L - r := by
        -- Note `6 ≤ j - 1 ≤ D - 2`, so `j ≤ D - 1` and `D - j + 2 ≤ D - 5`!
        have h1 : 2 ^ ((j - 1) + 1) ≤ 2 ^ (DParam L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (DParam L - (j - 1) + 1) ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rcases reach_spine_hub hL (c := j - 1) (e := 1) hc0 hcD
          (hmass ▸ hcut (j - 1) hc0 hcD) hgap with ⟨D₁, hr1, hpc⟩
      let pc : JVert L := JVert.spine (j - 1) (by omega)
      let vw : JVert L := JVert.word j hj7 hjD w hlen
      have hadj : (JGraph L hL).adj pc vw := Or.inl (JUp.spine_to_word j hj7 hjD hj8 w hlen)
      have hne : pc ≠ vw := by intro h; simp only [pc, vw] at h; cases h
      rcases path_push [vw] pc D₁ (by simp [hne]) ⟨hadj, trivial⟩ with ⟨D₂, hr2, _, hdel⟩
      simp only [List.length_singleton, pathWeight] at hdel
      have hgetLast : ([pc, vw]).getLast (by simp) = vw := rfl
      rw [hgetLast] at hdel
      have hpc' : 2 ≤ D₁ pc := hpc
      have hwin : 1 ≤ D₂ vw := by omega
      exact ⟨D₂, hr1.trans hr2, hwin⟩
  | spine c hc =>
    by_cases hc0 : c = 0
    · -- Reverse endpoint target `p_0`!
      subst hc0
      -- First try direct path pushing from `p_D` down to `p_0`
      let revFull := (spineList (L := L) 0 (DParam L) (by omega)).reverse
      by_cases hdir : FParam L ≤ pathWeight C' revFull
      · have hne : revFull ≠ [] := by
          intro h; have hl := congrArg List.length h
          rw [List.length_reverse, spineList_length] at hl; simp at hl
        cases hreq : revFull with
        | nil => exact absurd hreq hne
        | cons hd tl =>
          have hnd : (hd :: tl).Nodup := by
            rw [← hreq]; exact nodup_reverse_of_nodup (spineList_nodup 0 (DParam L) (by omega))
          have hch : AdjChain (JGraph L hL) (hd :: tl) := by
            rw [← hreq]; exact adjChain_reverse (spineList_adjChain hL 0 (DParam L) (by omega))
          rcases path_push tl hd C' hnd hch with ⟨D', hr', _, hdel⟩
          have hlen : tl.length = DParam L := by
            have h := congrArg List.length hreq
            simp only [revFull, List.length_reverse, spineList_length, List.length_cons] at h; omega
          have hlast : (hd :: tl).getLast (by simp) = p0 L := by
            have h := List.getLast_reverse (l := spineList (L := L) 0 (DParam L) (by omega)) hne
            calc (hd :: tl).getLast (by simp)
                = revFull.getLast hne := getLast_eq_of_eq hreq.symm _ _
              _ = (spineList (L := L) 0 (DParam L) (by omega)).head _ := h
              _ = p0 L := spineList_head 0 (DParam L) (by omega)
          rw [hlen, hlast, ← hreq] at hdel
          have hpos : 0 < FParam L := two_pow_pos _
          have hdiv : 1 ≤ pathWeight C' revFull / FParam L := by
            rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hdir
          exact ⟨D', hr', Nat.le_trans hdiv hdel⟩
      · -- Endpoint dichotomy `(3)`: `F < C' pD + 2 * r` and `0 < r`!
        have hCpD : FParam L < C' (pD L) + 2 * r := by
          have hdir' : ¬ FParam L ≤ pathWeight C' (spineList (L := L) 0 (DParam L) (by omega)).reverse := hdir
          rw [hmass] at hrev; omega
        -- Check whether ANY occupied word vertex `v` has reversed rank `D - v.rank ≥ h`
        by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ DParam L - v.rank
        · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
          have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
            unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
            rcases hv_mem with ⟨j, _, hm⟩; split at hm
            · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
              exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
            · cases hm
          rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
          -- Use `hub_delivery` with `o = pD`, `z = v`, `b = p0`, `f = D - j`, `toks = [(v, D - j)]`!
          have hf_le : DParam L - j ≤ DParam L := Nat.sub_le _ _
          have h1 := reverse_jUpPath hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen))
          rcases h1 with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
          have h2 := reverse_jUpPath hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen))
          rcases h2 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
          have hoz_len' : oz_rest.length = DParam L - j := hoz_len
          have hzb_len' : zb_rest.length = DParam L - (DParam L - j) := by
            simp only [JVert.rank, p0] at hzb_len; omega
          have hlast_idx : (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len']) = JVert.word j hj7 hjD w hlen := by
            have heq : (pD L :: oz_rest)[oz_rest.length]'(by simp) = (pD L :: oz_rest).getLast (by simp) := by
              rw [List.getLast_eq_getElem]; simp
            calc (pD L :: oz_rest)[DParam L - j]'(by simp [hoz_len'])
                = (pD L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; exact hoz_len'.symm
              _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
          apply hub_delivery (o := pD L) (z := JVert.word j hj7 hjD w hlen) (b := p0 L)
            (D := DParam L) (f := DParam L - j) hf_le
            hoz_nd hoz_ch hoz_len' hoz_last hzb_nd hzb_ch hzb_len' hzb_last
            [(JVert.word j hj7 hjD w hlen, DParam L - j)]
          · simp only [List.length_singleton]; exact two_pow_pos _
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
          · intro x; simp only [tokenBoard, boardAdd, unitBoard]
            by_cases hx : x = JVert.word j hj7 hjD w hlen
            · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
            · simp [hx]
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp
            refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch, hoz_len', hoz_last,
                    by simp [hoz_len'], hlast_idx⟩
          · simp only [total_cons, total_nil, Nat.add_zero]
            have hpow_ge : 2 ^ hParam L ≤ 2 ^ (DParam L - j) :=
              Nat.pow_le_pow_right (by omega) hv_rank
            unfold FParam at hCpD
            omega
        · -- Every residual word pebble has `D - j < h`, so `j > D - h > 8`: use hub `z = p_h`!
          let zh : JVert L := JVert.spine (hParam L) (by omega)
          have hzh_p0 := reverse_jUpPath hL (jUpPath_spine (L := L) (a := 0) (b := hParam L) (Nat.zero_le _) (by omega))
          rcases hzh_p0 with ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last⟩
          have hpD_zh := reverse_jUpPath hL (jUpPath_spine (L := L) (a := hParam L) (b := DParam L) (by omega) (Nat.le_refl _))
          rcases hpD_zh with ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last⟩
          -- Build token list containing `C' v` copies of `(v, D - v.rank)` for every `v ∈ allWordVerts L`!
          let toks : List (JVert L × Nat) :=
            (allWordVerts L).flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))
          have htoks_len : toks.length = r := by
            rw [← total_const_one]
            simp only [toks, total_flatMap]
            apply total_congr; intro v _
            rw [total_const_one, List.length_replicate]
          have htoks_sub : boardLe (tokenBoard toks) C' := by
            -- Prove for any Nodup list `ws` of vertices, `tokenBoard (ws.flatMap (fun v => replicate (C' v) (v, _))) x ≤ C' x`
            have haux : ∀ (ws : List (JVert L)) (x : JVert L), ws.Nodup →
                tokenBoard (ws.flatMap (fun v => List.replicate (C' v) (v, DParam L - v.rank))) x =
                if x ∈ ws then C' x else 0 := by
              intro ws x hnd
              have htb_app : ∀ (l₁ l₂ : List (JVert L × Nat)),
                  tokenBoard (l₁ ++ l₂) x = tokenBoard l₁ x + tokenBoard l₂ x := by
                intro l₁ l₂; induction l₁ with
                | nil => simp [tokenBoard]
                | cons p t ih => simp only [List.cons_append, tokenBoard, boardAdd, ih, Nat.add_assoc]
              have htb_rep : ∀ (n : Nat) (v : JVert L) (d : Nat),
                  tokenBoard (List.replicate n (v, d)) x = if x = v then n else 0 := by
                intro n v d; induction n with
                | zero => simp [tokenBoard]
                | succ k ih =>
                  simp only [List.replicate_succ, tokenBoard, boardAdd, unitBoard, ih]
                  by_cases hxv : x = v <;> simp [hxv]; omega
              induction ws with
              | nil => simp [tokenBoard]
              | cons v rest ih =>
                rw [List.nodup_cons] at hnd
                rw [List.flatMap_cons, htb_app, htb_rep, ih hnd.2]
                by_cases hxv : x = v
                · subst hxv; simp [hnd.1]
                · simp [hxv]
            intro x
            rw [haux (allWordVerts L) x (allWordVerts_nodup L)]
            split <;> omega
          have htoks_wsum : 2 * r ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) := by
            have h2each : ∀ p ∈ toks, 2 ≤ 2 ^ p.2 := by
              intro p hp
              simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
              rcases hp with ⟨v, hv_mem, _, rfl⟩
              have hv_lt : v.rank ≤ DParam L - 1 := by
                unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
                rcases hv_mem with ⟨j, _, hm⟩; split at hm
                · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩
                  simp only [JVert.rank]; have := j.isLt; omega
                · cases hm
              have h1 : 1 ≤ DParam L - v.rank := by omega
              have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) h1
              simpa using hpow
            have hle : BipartiteBalance.total toks (fun _ => 2 * 1) ≤ BipartiteBalance.total toks (fun p => 2 ^ p.2) :=
              total_le_total toks _ _ (fun p hp => h2each p hp)
            rw [total_scale_left, total_const_one, htoks_len] at hle
            exact hle
          apply hub_delivery (o := pD L) (z := zh) (b := p0 L)
            (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
            hoz_nd hoz_ch hoz_len hoz_last hzb_nd hzb_ch (by simp only [JVert.rank] at hzb_len ⊢; omega) hzb_last
            toks
          · rw [htoks_len]
            have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
            rw [hsub]; omega
          · intro p hp
            simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_mem, _, rfl⟩
            unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
            rcases hv_mem with ⟨j, _, hm⟩; split at hm
            · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨_, _, _, rfl⟩; intro h; cases h
            · cases hm
          · exact htoks_sub
          · intro p hp
            simp only [toks, List.mem_flatMap, List.mem_replicate] at hp
            rcases hp with ⟨v, hv_mem, hne0, rfl⟩
            have hlow_rev : DParam L - v.rank < hParam L := by
              apply Classical.byContradiction; intro hge
              exact hhigh ⟨v, hv_mem, by omega, by omega⟩
            have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
              unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
              rcases hv_mem with ⟨j, _, hm⟩; split at hm
              · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
                exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
              · cases hm
            rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
            have hj_gt : hParam L < j - 1 := by simp only [JVert.rank] at hlow_rev; omega
            have hj8 : j ≠ 8 := by omega
            -- Increasing path `zh -> ... -> p_{j-1} -> [j, w] -> ... -> p_D`, then reverse!
            have hp1 : JUpPath L zh (JVert.word j hj7 hjD w hlen) :=
              (jUpPath_spine (L := L) (a := hParam L) (b := j - 1) (by omega) (by omega)).trans
                (JUpPath.step (JUp.spine_to_word j hj7 hjD hj8 w hlen) (JUpPath.refl _))
            have hp2 : JUpPath L (JVert.word j hj7 hjD w hlen) (pD L) := jUpPath_to_pD _
            rcases concat_jUpPaths hL hp1 hp2 with ⟨fwd_rest, hnd_f, hch_f, hlen_f, hlast_f, hr_f, hvat_f⟩
            rcases reverse_chain_with_mid hnd_f hch_f hlast_f hr_f hvat_f with
              ⟨rev_rest, hnd_r, hch_r, hlen_r, hlast_r, hr_r, hvat_r⟩
            have hidx_eq : fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank) = DParam L - j := by
              simp only [zh, pD, JVert.rank] at hlen_f ⊢; omega
            refine ⟨by simp [JVert.rank]; omega, by simp [JVert.rank]; omega,
                    rev_rest, hnd_r, hch_r, by rw [hlen_r, hlen_f]; rfl, hlast_r,
                    by simp only [JVert.rank]; rw [← hidx_eq]; exact hr_r, ?_⟩
            calc (pD L :: rev_rest)[DParam L - j]'(by rw [← hidx_eq]; exact hr_r)
                = (pD L :: rev_rest)[fwd_rest.length - ((JVert.word j hj7 hjD w hlen).rank - zh.rank)]'hr_r := by
                    congr 1; exact hidx_eq.symm
              _ = JVert.word j hj7 hjD w hlen := hvat_r
          · unfold FParam at hCpD; omega
    · by_cases hcD : c = DParam L
      · -- Forward endpoint target `p_D`!
        subst hcD
        let fwdFull := spineList (L := L) 0 (DParam L) (by omega)
        by_cases hdir : FParam L ≤ pathWeight C' fwdFull
        · have hsp : fwdFull = p0 L :: fwdFull.tail := by
            have hDpos : 0 < DParam L := by omega
            cases hD_eq : DParam L with
            | zero => omega
            | succ k => simp [fwdFull, hD_eq, spineList, p0]
          rcases path_push fwdFull.tail (p0 L) C'
              (by rw [← hsp]; exact spineList_nodup 0 (DParam L) (by omega))
              (by rw [← hsp]; exact spineList_adjChain hL 0 (DParam L) (by omega)) with ⟨D', hr', _, hdel⟩
          have hlen : fwdFull.tail.length = DParam L := by
            have h : fwdFull.length = DParam L + 1 := spineList_length (L := L) 0 (DParam L) (by omega)
            rw [hsp, List.length_cons] at h; omega
          have hlast : (p0 L :: fwdFull.tail).getLast (by simp) = pD L := by
            calc (p0 L :: fwdFull.tail).getLast (by simp)
                = fwdFull.getLast (spineList_ne_nil 0 (DParam L) (by omega)) :=
                    getLast_eq_of_eq hsp.symm _ _
              _ = JVert.spine (0 + DParam L) (by omega) := spineList_last 0 (DParam L) (by omega)
              _ = pD L := JVert.spine_eq_cast (Nat.zero_add (DParam L))
          rw [hlen, hlast, ← hsp] at hdel
          have hpos : 0 < FParam L := two_pow_pos _
          have hdiv : 1 ≤ pathWeight C' fwdFull / FParam L := by
            rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hdir
          exact ⟨D', hr', Nat.le_trans hdiv hdel⟩
        · -- Endpoint dichotomy `(3)`: `F < C' p0 + 2 * r` and `0 < r`!
          have hCp0 : FParam L < C' (p0 L) + 2 * r := by
            have hdir' : ¬ FParam L ≤ pathWeight C' (spineList (L := L) 0 (DParam L) (by omega)) := hdir
            rw [hmass] at hfwd; omega
          have hr_pos : 0 < r := by
            have hCp0_le : C' (p0 L) ≤ FParam L := by
              have h1 : C' (p0 L) ≤ pathWeight C' fwdFull := by
                have hne := spineList_ne_nil (L := L) 0 (DParam L) (by omega)
                cases hfe : fwdFull with
                | nil => exact absurd hfe hne
                | cons hd tl =>
                  have hhd : hd = p0 L :=
                    (head_eq_of_eq hfe.symm (by simp) hne).trans
                      (spineList_head (L := L) 0 (DParam L) (by omega))
                  rw [← hhd]; exact head_le_pathWeight C' hd tl
              omega
            omega
          -- Check if ANY occupied word vertex `v` has forward rank `v.rank ≥ h`
          by_cases hhigh : ∃ v ∈ allWordVerts L, 1 ≤ C' v ∧ hParam L ≤ v.rank
          · rcases hhigh with ⟨v, hv_mem, hv_occ, hv_rank⟩
            have hv_word : ∃ j hj7 hjD w hlen, v = JVert.word j hj7 hjD w hlen := by
              unfold allWordVerts at hv_mem; rw [List.mem_flatMap] at hv_mem
              rcases hv_mem with ⟨j, _, hm⟩; split at hm
              · rw [mem_wordsAtRank_iff] at hm; rcases hm with ⟨w, hlen, _, rfl⟩
                exact ⟨j.val, ‹_›, by have := j.isLt; omega, w, hlen, rfl⟩
              · cases hm
            rcases hv_word with ⟨j, hj7, hjD, w, hlen, rfl⟩
            rcases jUpPath_to_chain hL (jUpPath_from_p0 hL (JVert.word j hj7 hjD w hlen)) with
              ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
            rcases jUpPath_to_chain hL (jUpPath_to_pD (JVert.word j hj7 hjD w hlen)) with
              ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
            have hlast_idx : (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank]) = JVert.word j hj7 hjD w hlen := by
              have heq : (p0 L :: oz_rest)[oz_rest.length]'(by simp) = (p0 L :: oz_rest).getLast (by simp) := by
                rw [List.getLast_eq_getElem]; simp
              calc (p0 L :: oz_rest)[j]'(by simp [hoz_len, p0, JVert.rank])
                  = (p0 L :: oz_rest)[oz_rest.length]'(by simp) := by congr 1; simp [hoz_len, p0, JVert.rank]
                _ = JVert.word j hj7 hjD w hlen := heq.trans hoz_last
            apply hub_delivery (o := p0 L) (z := JVert.word j hj7 hjD w hlen) (b := pD L)
              (D := DParam L) (f := j) (by omega)
              hoz_nd hoz_ch (by simpa [p0, JVert.rank] using hoz_len) hoz_last
              hzb_nd hzb_ch (by simpa [pD, JVert.rank] using hzb_len) hzb_last
              [(JVert.word j hj7 hjD w hlen, j)]
            · simp only [List.length_singleton]; exact two_pow_pos _
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp; intro h; cases h
            · intro x; simp only [tokenBoard, boardAdd, unitBoard]
              by_cases hx : x = JVert.word j hj7 hjD w hlen
              · subst hx; simp only [ite_true, Nat.add_zero]; exact hv_occ
              · simp [hx]
            · intro p hp; simp only [List.mem_singleton] at hp; subst hp
              refine ⟨by omega, Nat.le_refl _, oz_rest, hoz_nd, hoz_ch,
                      by simpa [p0, JVert.rank] using hoz_len, hoz_last,
                      by simp [hoz_len, p0, JVert.rank], hlast_idx⟩
            · simp only [total_cons, total_nil, Nat.add_zero]
              have hpow_ge : 2 ^ hParam L ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hv_rank
              unfold FParam at hCp0; omega
          · -- ALL residual word pebbles lie at ranks `7 ≤ j < h < 2h`!
            -- Define `r_j := sum of C' on word vertices at rank j` (only 1-letter words `[j, [a]]`!)
            let singleAt (j : Nat) (hj7 : 7 ≤ j) (hjD : j ≤ DParam L - 1) (a : Letter L) : JVert L :=
              JVert.word j hj7 hjD (singleWord a) (singleWord_len_le a _)
            let rAt (j : Nat) : Nat :=
              if hj7 : 7 ≤ j then
                if hjh : j < hParam L then
                  BipartiteBalance.total (allLetters L) (fun a => C' (singleAt j hj7 (by omega) a))
                else 0
              else 0
            -- Prove `r = ∑_{j < h} rAt j`!
            have hr_eq_sum : r = BipartiteBalance.total (finList (hParam L)) (fun i => rAt i.val) := by
              -- Split `allWordVerts L` by rank `j : Fin (DParam L)`
              have hsplit_all : r = BipartiteBalance.total (finList (DParam L)) (fun j =>
                  if hj7 : 7 ≤ j.val then
                    BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
                  else 0) := by
                simp only [r, allWordVerts, total_flatMap]
                apply total_congr; intro j _
                split
                · rfl
                · rfl
              rw [hsplit_all]
              -- Ranks `j ≥ h` contribute 0 (by `¬ hhigh`)
              have hhigh0 : ∀ (j : Fin (DParam L)), hParam L ≤ j.val →
                  (if hj7 : 7 ≤ j.val then
                    BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C'
                  else 0) = 0 := by
                intro j hjh
                split
                · apply total_eq_zero_of_all_zero; intro v hv
                  have hv_in : v ∈ allWordVerts L := by
                    unfold allWordVerts; rw [List.mem_flatMap]
                    refine ⟨j, mem_finList j, ?_⟩
                    simp only [‹7 ≤ j.val›, dite_true]; exact hv
                  have hvr : v.rank = j.val := by
                    rw [mem_wordsAtRank_iff] at hv
                    rcases hv with ⟨_, _, _, rfl⟩; rfl
                  by_cases hc0 : C' v = 0
                  · exact hc0
                  · exfalso; exact hhigh ⟨v, hv_in, by omega, by omega⟩
                · rfl
              -- For `7 ≤ j < h`, `wordsAtRank` consists of exact 1-letter words `[j, singleWord a]`,
              -- so its sum equals `rAt j`!
              have hlow_eq : ∀ (j : Nat) (hj7 : 7 ≤ j) (hjh : j < hParam L),
                  BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' = rAt j := by
                intro j hj7 hjh
                simp only [rAt, hj7, hjh, dite_true]
                -- Bijection between `wordsAtRank j ... (allWords L)` and `(allLetters L).map (singleAt j ...)`
                let sList := (allLetters L).map (singleAt j hj7 (by omega))
                have hs_nd : sList.Nodup :=
                  nodup_map_inj (fun a₁ a₂ heq => by cases heq; rfl) (allLetters_nodup L)
                have hw_nd : (wordsAtRank j hj7 (by omega) (allWords L)).Nodup :=
                  wordsAtRank_nodup _ _ _ (allWords_nodup L)
                have hmem_iff : ∀ v, v ∈ wordsAtRank j hj7 (by omega) (allWords L) ↔ v ∈ sList := by
                  intro v
                  rw [mem_wordsAtRank_iff]
                  constructor
                  · rintro ⟨w, hlen, _, rfl⟩
                    have hlen1 := word_len_one_of_lt_2h hL (by omega) w hlen
                    cases hwl : w.letters with
                    | nil => exact absurd hwl w.ne_nil
                    | cons a tl =>
                      cases tl with
                      | cons _ _ => simp [hwl] at hlen1
                      | nil =>
                        have hweq : w = singleWord a := Word.ext hwl
                        subst hweq
                        rw [List.mem_map]
                        exact ⟨a, mem_allLetters a, rfl⟩
                  · intro hv
                    rw [List.mem_map] at hv
                    rcases hv with ⟨a, _, rfl⟩
                    exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
                -- Same elements & both Nodup => equal `BipartiteBalance.total`!
                have hperm_sum : ∀ (l₁ l₂ : List (JVert L)), l₁.Nodup → l₂.Nodup →
                    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → BipartiteBalance.total l₁ C' = BipartiteBalance.total l₂ C' := by
                  intro l₁ l₂ h1 h2 hiff
                  induction l₁ generalizing l₂ with
                  | nil =>
                    cases l₂ with
                    | nil => rfl
                    | cons b _ => exfalso; exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
                  | cons a t ih =>
                    rw [List.nodup_cons] at h1
                    have ha2 : a ∈ l₂ := (hiff a).mp (List.Mem.head t)
                    rcases List.append_of_mem ha2 with ⟨p, q, rfl⟩
                    have hpq_nd : (p ++ q).Nodup := by
                      rw [List.nodup_append] at h2 ⊢
                      rw [List.nodup_cons] at h2
                      exact ⟨h2.1, h2.2.1.2, fun x hx y hy => h2.2.2 x hx y (List.Mem.tail a hy)⟩
                    have hiff' : ∀ x, x ∈ t ↔ x ∈ p ++ q := by
                      intro x
                      constructor
                      · intro hx
                        have hx2 := (hiff x).mp (List.Mem.tail a hx)
                        rw [List.mem_append, List.mem_cons] at hx2
                        rw [List.mem_append]
                        rcases hx2 with h_l | rfl | h_r
                        · exact Or.inl h_l
                        · exact absurd hx h1.1
                        · exact Or.inr h_r
                      · intro hx
                        have hxa : x ≠ a := by
                          rw [List.nodup_append] at h2
                          rw [List.nodup_cons] at h2
                          rw [List.mem_append] at hx
                          rintro rfl
                          rcases hx with h_l | h_r
                          · exact h2.2.2 x h_l x (List.Mem.head q) rfl
                          · exact h2.2.1.1 h_r
                        have hx2 : x ∈ p ++ a :: q := by
                          rw [List.mem_append] at hx ⊢
                          rcases hx with h_l | h_r
                          · exact Or.inl h_l
                          · exact Or.inr (List.Mem.tail a h_r)
                        have hxt := (hiff x).mpr hx2
                        cases hxt with
                        | head => exact absurd rfl hxa
                        | tail _ hm => exact hm
                    rw [total_cons, total_append, total_cons, ih (p ++ q) h1.2 hpq_nd hiff', total_append]
                    omega
                rw [hperm_sum _ sList hw_nd hs_nd hmem_iff, total_map]
              -- Truncate `finList (DParam L)` at `hParam L`
              have htrunc : ∀ (n m : Nat) (g : Nat → Nat),
                  (∀ k, n ≤ k → g k = 0) →
                  BipartiteBalance.total (finList (n + m)) (fun i => g i.val) =
                  BipartiteBalance.total (finList n) (fun i => g i.val) := by
                intro n m g hg
                induction m with
                | zero => rfl
                | succ k ih =>
                  have heq : n + (k + 1) = (n + k) + 1 := by omega
                  have hstep : BipartiteBalance.total (finList ((n + k) + 1)) (fun i => g i.val) =
                      BipartiteBalance.total (finList (n + k)) (fun i => g i.val) + g (n + k) := by
                    simp [finList, total_append, total_map]
                  rw [total_finList_cast (by omega : n + (k + 1) = (n + k) + 1), hstep, hg (n + k) (by omega), Nat.add_zero, ih]
              let gRank : Nat → Nat := fun j =>
                if hjD' : j < DParam L then
                  if hj7 : 7 ≤ j then BipartiteBalance.total (wordsAtRank j hj7 (by omega) (allWords L)) C' else 0
                else 0
              have hD_add : hParam L + (DParam L - hParam L) = DParam L := by omega
              have hL_eq : BipartiteBalance.total (finList (DParam L)) (fun j =>
                  if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
                  BipartiteBalance.total (finList (hParam L + (DParam L - hParam L))) (fun i => gRank i.val) := by
                have hc1 : BipartiteBalance.total (finList (DParam L)) (fun j =>
                    if hj7 : 7 ≤ j.val then BipartiteBalance.total (wordsAtRank j.val hj7 (by have := j.isLt; omega) (allWords L)) C' else 0) =
                    BipartiteBalance.total (finList (DParam L)) (fun i => gRank i.val) := by
                  apply total_congr; intro j _
                  simp only [gRank, j.isLt, dite_true]
                rw [hc1, total_finList_cast hD_add.symm]
              rw [hL_eq, htrunc (hParam L) (DParam L - hParam L) gRank (fun k hk => by
                simp only [gRank]
                split
                · exact hhigh0 ⟨k, ‹_›⟩ hk
                · rfl)]
              apply total_congr; intro i _
              simp only [gRank]
              have hiD : i.val < DParam L := by have := i.isLt; omega
              simp only [hiD, dite_true]
              by_cases hi7 : 7 ≤ i.val
              · simp only [hi7, dite_true]; exact hlow_eq i.val hi7 i.isLt
              · simp only [hi7, dite_false, rAt]
            -- Apply `dominant_rank_exists` to `rAt`!
            rcases dominant_rank_exists (by omega : 8 ≤ hParam L) rAt (fun j hj => by
              simp [rAt, show ¬ (7 ≤ j) by omega]) with ⟨j₀, hj0_7, hj0_h, hdom⟩
            rw [← hr_eq_sum] at hdom
            -- Occupied letters `A` at rank `j₀`
            let A := (allLetters L).filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))
            have hA_nd : A.Nodup := nodup_filter_list _ (allLetters_nodup L)
            -- `rAt j₀ ≤ 3 * A.length` since each occupied site holds `≤ 3` pebbles!
            have hr0_le : rAt j₀ ≤ 3 * A.length := by
              simp only [rAt, hj0_7, hj0_h, dite_true]
              have hfilt_len : 3 * A.length = BipartiteBalance.total (allLetters L)
                  (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
                have haux : ∀ (ls : List (Letter L)),
                    3 * (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
                    BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 3 else 0) := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons a rest ih =>
                    rw [List.filter_cons, total_cons]
                    by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
                    · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha]
                      rw [Nat.mul_add, Nat.mul_one, ih]; omega
                    · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
                exact haux (allLetters L)
              rw [hfilt_len]
              apply total_le_total; intro a _
              by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
              · simp only [ha, ite_true]
                have hmem_w : singleAt j₀ hj0_7 (by omega) a ∈ allWordVerts L := by
                  unfold allWordVerts; rw [List.mem_flatMap]
                  refine ⟨⟨j₀, by omega⟩, mem_finList _, ?_⟩
                  simp only [hj0_7, dite_true, mem_wordsAtRank_iff]
                  exact ⟨singleWord a, singleWord_len_le a _, mem_allWords (by omega) _, rfl⟩
                have hle3 := hres _ hmem_w
                simp only [singleAt] at hle3 ⊢
                simp only [redGroupSize] at hle3
                split at hle3 <;> omega
              · simp only [ha, ite_false]; omega
            have hA_ne : A ≠ [] := by
              intro hnil
              have hlen0 : A.length = 0 := by rw [hnil]; rfl
              rw [hlen0, Nat.mul_zero] at hr0_le
              have hr0_eq0 : rAt j₀ = 0 := by omega
              rw [hr0_eq0, Nat.mul_zero] at hdom
              omega
            -- Apply Selection Lemma to `A`!
            rcases selection_lemma A hA_ne hA_nd with ⟨w, hw_sub, hw_len4⟩
            have h2r_le : 2 * r ≤ w.letters.length * 2 ^ j₀ := by
              have h12 : rAt j₀ ≤ 12 * w.letters.length := by omega
              have hmul : 2 ^ j₀ * rAt j₀ ≤ 2 ^ j₀ * (12 * w.letters.length) :=
                Nat.mul_le_mul_left _ h12
              have h64 : 64 * r ≤ 12 * (w.letters.length * 2 ^ j₀) := by
                have heq : 2 ^ j₀ * (12 * w.letters.length) = 12 * (w.letters.length * 2 ^ j₀) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) 12, Nat.mul_assoc, Nat.mul_comm (2 ^ j₀) w.letters.length]
                omega
              omega
            -- Hub `z = [D - h, w]` at rank `f = D - h`!
            have hw_len_Dh : w.letters.length ≤ max 1 ((DParam L - hParam L) / hParam L) := by
              have hw_m : w.letters.length ≤ mParam L := w.length_le_m (by omega)
              have hDh_eq : DParam L - hParam L = (mParam L + 2) * hParam L := by
                unfold DParam; rw [Nat.add_mul, Nat.add_mul]; omega
              have hdiv : (DParam L - hParam L) / hParam L = mParam L + 2 := by
                rw [hDh_eq]; exact Nat.mul_div_cancel (mParam L + 2) (by omega)
              omega
            let zw := JVert.word (DParam L - hParam L) (by omega) (by omega) w hw_len_Dh
            rcases jUpPath_to_chain hL (jUpPath_from_p0 hL zw) with
              ⟨oz_rest, hoz_nd, hoz_ch, hoz_len, hoz_last, _, _⟩
            rcases jUpPath_to_chain hL (jUpPath_to_pD zw) with
              ⟨zb_rest, hzb_nd, hzb_ch, hzb_len, hzb_last, _, _⟩
            -- Build 1 chosen token `(singleAt j₀ a, j₀)` for each `a ∈ w.letters`!
            let toks : List (JVert L × Nat) := w.letters.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))
            have htoks_len : toks.length = w.letters.length := List.length_map _
            have hw_le_r : w.letters.length ≤ r := by
              have hA_le_r0 : A.length ≤ rAt j₀ := by
                simp only [rAt, hj0_7, hj0_h, dite_true]
                have hfilt_len : A.length = BipartiteBalance.total (allLetters L)
                    (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
                  have haux : ∀ (ls : List (Letter L)),
                      (ls.filter (fun a => decide (1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)))).length =
                      BipartiteBalance.total ls (fun a => if 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) then 1 else 0) := by
                    intro ls; induction ls with
                    | nil => rfl
                    | cons a rest ih =>
                      rw [List.filter_cons, total_cons]
                      by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a)
                      · rw [decide_eq_true ha]; simp only [ite_true, List.length_cons, ha, ih]; omega
                      · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ite_false, ha, Nat.zero_add, ih]
                  exact haux (allLetters L)
                rw [hfilt_len]
                apply total_le_total; intro a _
                by_cases ha : 1 ≤ C' (singleAt j₀ hj0_7 (by omega) a) <;> simp [ha]
              have hr0_le_r : rAt j₀ ≤ r := by
                rw [hr_eq_sum]
                exact single_le_total (mem_finList ⟨j₀, hj0_h⟩) (fun i => rAt i.val)
              -- Also `w.letters.length ≤ A.length` since `w.letters ⊆ A` and both Nodup!
              have hw_le_A : w.letters.length ≤ A.length := by
                have haux : ∀ (us vs : List (Letter L)), us.Nodup → vs.Nodup → (∀ x ∈ us, x ∈ vs) →
                    us.length ≤ vs.length := by
                  intro us vs hus hvs hsub
                  induction us generalizing vs with
                  | nil => exact Nat.zero_le _
                  | cons u ur ih =>
                    rw [List.nodup_cons] at hus
                    rcases List.append_of_mem (hsub u (List.Mem.head ur)) with ⟨p, q, rfl⟩
                    have hpq_nd : (p ++ q).Nodup := by
                      rw [List.nodup_append] at hvs ⊢
                      rw [List.nodup_cons] at hvs
                      exact ⟨hvs.1, hvs.2.1.2, fun x hx y hy => hvs.2.2 x hx y (List.Mem.tail u hy)⟩
                    have hrec := ih (p ++ q) hus.2 hpq_nd (fun x hx => by
                      have hm := hsub x (List.Mem.tail u hx)
                      rw [List.mem_append, List.mem_cons] at hm
                      rw [List.mem_append]
                      rcases hm with h1 | rfl | h2
                      · exact Or.inl h1
                      · exact absurd hx hus.1
                      · exact Or.inr h2)
                    simp only [List.length_cons, List.length_append] at hrec ⊢
                    omega
                exact haux w.letters A w.nodup hA_nd hw_sub
              omega
            apply hub_delivery (o := p0 L) (z := zw) (b := pD L)
              (D := DParam L) (f := DParam L - hParam L) (Nat.sub_le _ _)
              hoz_nd hoz_ch (by simpa [p0, zw, JVert.rank] using hoz_len) hoz_last
              hzb_nd hzb_ch (by simpa [pD, zw, JVert.rank] using hzb_len) hzb_last
              toks
            · rw [htoks_len]
              have hsub : DParam L - (DParam L - hParam L) = hParam L := by omega
              rw [hsub]; omega
            · intro p hp
              rw [List.mem_map] at hp; rcases hp with ⟨a, _, rfl⟩
              intro h; cases h
            · -- `tokenBoard toks ≤ C'`: `toks` has distinct vertices `singleAt j₀ a`, each with `1 ≤ C'`!
              have htb_map : ∀ (ls : List (Letter L)) (x : JVert L), ls.Nodup →
                  tokenBoard (ls.map (fun a => (singleAt j₀ hj0_7 (by omega) a, j₀))) x =
                  if ∃ a ∈ ls, x = singleAt j₀ hj0_7 (by omega) a then 1 else 0 := by
                intro ls x hnd
                induction ls with
                | nil => simp [tokenBoard]
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, tokenBoard, boardAdd, unitBoard, ih hnd.2]
                  by_cases hxa : x = singleAt j₀ hj0_7 (by omega) a
                  · subst hxa
                    have hnot : ¬ ∃ b ∈ rest, singleAt j₀ hj0_7 (by omega) a = singleAt j₀ hj0_7 (by omega) b := by
                      rintro ⟨b, hb, heq⟩
                      have hab : a = b := by cases heq; rfl
                      exact hnd.1 (hab ▸ hb)
                    simp [hnot]
                  · have hiff : (∃ b ∈ a :: rest, x = singleAt j₀ hj0_7 (by omega) b) ↔
                                (∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b) := by
                      constructor
                      · rintro ⟨b, hb, rfl⟩; cases hb with
                        | head => exact absurd rfl hxa
                        | tail _ hm => exact ⟨b, hm, rfl⟩
                      · rintro ⟨b, hb, rfl⟩; exact ⟨b, List.Mem.tail a hb, rfl⟩
                    by_cases hr' : ∃ b ∈ rest, x = singleAt j₀ hj0_7 (by omega) b
                    · simp [hxa, hr']
                    · simp [hxa, hr']
              intro x
              rw [htb_map w.letters x w.nodup]
              split
              · rename_i hexLetter
                rcases hexLetter with ⟨a, ha, rfl⟩
                have haA := hw_sub a ha
                rw [List.mem_filter] at haA
                exact of_decide_eq_true haA.2
              · exact Nat.zero_le _
            · -- For each `a ∈ w.letters`, build increasing path `p_0 -> [j₀, a] -> [m*h, a] -> [m*h+|w|-1, w] -> [D-h, w]`!
              intro p hp
              rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
              have hp1 : JUpPath L (p0 L) (singleAt j₀ hj0_7 (by omega) a) := jUpPath_from_p0 hL _
              rcases word_insert_from_single hL w ha with ⟨hj0m, hjDm, hlen0m, hj7f, hjDf, hlenf, hins_path⟩
              have hj0_le_mh : j₀ ≤ mParam L * hParam L := by
                have h1 : 1 * hParam L ≤ mParam L * hParam L := Nat.mul_le_mul_right _ (by omega)
                omega
              rcases word_repeat_path hj0_7 hj0_le_mh hjDm (singleWord a) (singleWord_len_le a _) with
                ⟨hlen_mh, hrep1⟩
              have hwf_le_Dh : mParam L * hParam L + (w.letters.length - 1) ≤ DParam L - hParam L := by
                have hD_eq : DParam L = mParam L * hParam L + 3 * hParam L := by
                  unfold DParam; exact Nat.add_mul _ _ _
                have hwm : w.letters.length ≤ mParam L := w.length_le_m (by omega)
                have hmh : mParam L ≤ hParam L := by
                  have hsq : mParam L ≤ mParam L * mParam L := Nat.le_mul_self _
                  unfold hParam; rw [Nat.pow_two]; omega
                omega
              rcases word_repeat_path hj7f hwf_le_Dh (by omega) w hlenf with ⟨hlen_Dh', hrep2⟩
              have hmid_eq : JVert.word (mParam L * hParam L) (by omega) hjDm (singleWord a) hlen_mh =
                             JVert.word (mParam L * hParam L) hj0m hjDm (singleWord a) hlen0m :=
                JVert.word_eq_cast rfl rfl
              have hzw_eq : JVert.word (DParam L - hParam L) (by omega) (by omega) w hlen_Dh' = zw :=
                JVert.word_eq_cast rfl rfl
              have hp2 : JUpPath L (singleAt j₀ hj0_7 (by omega) a) zw :=
                (hmid_eq ▸ hrep1).trans (hins_path.trans (hzw_eq ▸ hrep2))
              rcases concat_jUpPaths hL hp1 hp2 with ⟨rest, hnd, hch, hlen_r, hlast_r, hr_lt, hvat⟩
              refine ⟨by omega, by omega, rest, hnd, hch, by simpa [p0, zw, JVert.rank] using hlen_r,
                      hlast_r, by simpa [p0, singleAt, JVert.rank] using hr_lt,
                      by simpa [p0, singleAt, JVert.rank] using hvat⟩
            · -- Budget check: `2^D ≤ C' p0 + ∑ 2^j₀`
              have hsum_toks : BipartiteBalance.total toks (fun p => 2 ^ p.2) = w.letters.length * 2 ^ j₀ := by
                simp only [toks, total_map]
                have hconst : BipartiteBalance.total w.letters (fun _ => 2 ^ j₀) =
                              BipartiteBalance.total w.letters (fun _ => 1 * 2 ^ j₀) := by
                  apply total_congr; intro _ _; simp
                rw [hconst, total_scale_right, total_const_one]
              rw [hsum_toks]
              unfold FParam at hCp0; omega
      · -- Internal spine target `p_c` with `0 < c < D`!
        have hgap : 2 ^ (c + 0) + 2 ^ (DParam L - c + 0) ≤ FParam L - r := by
          have hconv : 2 ^ c + 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 1) + 2 ^ (DParam L - 4) := by
            by_cases hc1 : c = 1
            · subst hc1
              have h1 : 2 ^ 1 ≤ 2 ^ (DParam L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            · by_cases hcD1 : c = DParam L - 1
              · subst hcD1
                have h1 : 2 ^ (DParam L - (DParam L - 1)) ≤ 2 ^ (DParam L - 4) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · have h1 : 2 ^ c ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 2 ^ (DParam L - c) ≤ 2 ^ (DParam L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
                have h3 : 2 ^ (DParam L - 1) = 2 * 2 ^ (DParam L - 2) := by
                  have heq : DParam L - 1 = (DParam L - 2) + 1 := by omega
                  rw [heq, Nat.pow_succ, Nat.mul_comm]
                have h4 : 0 ≤ 2 ^ (DParam L - 4) := Nat.zero_le _
                omega
          simp only [Nat.add_zero]
          omega
        rcases reach_spine_hub hL (c := c) (e := 0) (by omega) (by omega)
            (hmass ▸ hcut c (by omega) (by omega)) hgap with ⟨D', hr', hwin⟩
        exact ⟨D', hr', hwin⟩

/-- Exact Ordinary Pebbling Number of `J(L)`: `π(J(L)) = 2^D` for every `L ≥ 4`! -/
theorem factor_exact_price {L : Nat} (hL : 4 ≤ L) :
    HasExactPrice (JGraph L hL) (FParam L) := by
  refine ⟨two_pow_pos (DParam L),
          hasUpperPrice_of_exact (fun C t hmass => factor_upper_exact hL C t hmass),
          lowerWitness L, pD L, factor_lower_bound hL⟩

end BipartiteSquare


-- Main
/-
Copyright 2026 Sulaiman Appozai (original Core Lean 4.34.1 formalization, Apache-2.0);
Lean 4.36.0 module port & Mathlib/FormalConjectures bridge by Tyler Wildberger (2026).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/


/-!
# End-to-End Refutation of Graham's Conjecture on Bipartite Squares

This module combines:
- `Balance.lean` (balance certificate),
- `Model.lean` (ordinary graph pebbling, Cartesian products, `HasExactPrice`, `UniversalGraham`),
- `PlayBalance.lean` (finite-play conservation, rank-weight dissipation, crossing bound via `BipartiteBalance.crossing_count`),
- `WordGraph.lean` (symbolic finite graph family `J(L)` with `Connected`, `Bipartite`, `selection_lemma`),
- `ProductLoss.lean` (product unreachability on `J(L) □ J(L)` for all `L ≥ 2^21` via `BipartiteBalance.balance_certificate`,
  `BipartiteBalance.arc_rate`, `BipartiteBalance.crossing_count`, and `BipartiteBalance.square_contradiction`), and
- `FactorPrice.lean` (exact ordinary pebbling number `π(J(L)) = 2^D` for all `L ≥ 4`).

Core Lean 4.34.1 end-to-end refutation module.
-/

namespace BipartiteSquare

/-- Main parametric theorem:
    For every `L ≥ 2^21`, the finite simple graph `J(L)` is connected and bipartite with exact
    ordinary pebbling number `F = 2^D`, and the explicit board `X0` on `J(L) □ J(L)` has total mass
    `F^2 + (3L - 24U)B - 1`, places no 1- or 2-pebble piles anywhere, and fails to solve `(p_D, p_D)`. -/
theorem main_parametric_bipartite_square_disproof (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    HasExactPrice (JGraph L hL) (FParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) =
      FParam L * FParam L + (3 * L - 24 * UParam) * BParam L - 1 ∧
    (∀ p, X0 hL p = 0 ∨ 3 ≤ X0 hL p) ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0 hL) (pD L, pD L) := by
  have hb := L_ge_2pow21_bounds hL21
  have hL := hb.1
  refine ⟨JGraph_connected hL, JGraph_bipartite hL, factor_exact_price hL,
          (X0_mass hL21).2, ?_, X0_not_solves hL21⟩
  intro p
  rcases X0_support_no_one_two hL21 p with h0 | h3 | hge3
  · exact Or.inl h0
  · exact Or.inr (by omega)
  · exact Or.inr hge3

/-- Exact-budget specialization: for every `L ≥ 2^21`, there is a losing board of mass exactly
    `π(J(L))^2 = F^2` on the bipartite square `J(L) □ J(L)`. -/
theorem main_exact_budget_disproof (L : Nat) (hL21 : 2 ^ 21 ≤ L) :
    let hL := (L_ge_2pow21_bounds hL21).1
    Connected (JGraph L hL) ∧
    Bipartite (JGraph L hL) ∧
    HasExactPrice (JGraph L hL) (FParam L) ∧
    mass (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) = FParam L * FParam L ∧
    ¬ Solves (Cart (JGraph L hL) (JGraph L hL)) (X0Exact hL) (pD L, pD L) := by
  have hL := (L_ge_2pow21_bounds hL21).1
  rcases X0Exact_mass_and_loss hL21 with ⟨hmass, hloss⟩
  exact ⟨JGraph_connected hL, JGraph_bipartite hL, factor_exact_price hL, hmass, hloss⟩

/-- Unbounded additive excess on bipartite squares: for every prescribed gap `G : Nat`, there exists
    a finite connected bipartite graph `J` with exact ordinary pebbling number `P` and a board `X`
    on `J □ J` of mass at least `P^2 + G` (with no 1- or 2-pebble piles) that fails to solve some target `t`. -/
theorem main_unbounded_additive_gap (G : Nat) :
    ∃ (V : Type) (J : Graph V) (P : Nat) (X : Board (V × V)) (t : V × V),
      Connected J ∧ Bipartite J ∧ HasExactPrice J P ∧
      P * P + G ≤ mass (Cart J J) X ∧
      (∀ p, X p = 0 ∨ 3 ≤ X p) ∧
      ¬ Solves (Cart J J) X t := by
  let L := G + 2 ^ 21
  have hL21 : 2 ^ 21 ≤ L := by omega
  rcases main_parametric_bipartite_square_disproof L hL21 with
    ⟨hconn, hbip, hprice, hmass, hsupp, hloss⟩
  let hL := (L_ge_2pow21_bounds hL21).1
  have hB : 1 ≤ BParam L := two_pow_pos _
  have hU : UParam = 65536 := rfl
  have hgap : G + 1 ≤ (3 * L - 24 * UParam) * BParam L := by
    have h1 : G + 1 ≤ 3 * L - 24 * UParam := by omega
    have h2 : (3 * L - 24 * UParam) * 1 ≤ (3 * L - 24 * UParam) * BParam L :=
      Nat.mul_le_mul_left _ hB
    omega
  refine ⟨JVert L, JGraph L hL, FParam L, X0 hL, (pD L, pD L),
          hconn, hbip, hprice, ?_, hsupp, hloss⟩
  omega

/-- Closed, zero-hypothesis refutation of Graham's conjecture specialized to squares of
    identical connected bipartite graphs. -/
theorem refutes_universal_graham_square_bipartite : ¬ UniversalGrahamSquareBipartite := by
  have hL21 : 2 ^ 21 ≤ 2 ^ 21 := Nat.le_refl _
  rcases main_exact_budget_disproof (2 ^ 21) hL21 with ⟨hconn, hbip, hprice, hmass, hloss⟩
  let hL := (L_ge_2pow21_bounds hL21).1
  exact (refute_graham_from_square_witness (JGraph (2 ^ 21) hL) (FParam (2 ^ 21))
    hconn hbip hprice.2.1 (X0Exact hL) (pD (2 ^ 21), pD (2 ^ 21)) (by omega) hloss).1

/-- Closed, zero-hypothesis refutation of ordinary universal Graham's pebbling conjecture. -/
theorem refutes_universal_graham : ¬ UniversalGraham :=
  fun h => refutes_universal_graham_square_bipartite (universalGraham_implies_square_bipartite h)

end BipartiteSquare


-- Bridge
/-
Copyright 2026 Tyler Wildberger.
Semantic bridge from Sulaiman Appozai's Core Lean pebbling counterexample (`GrahamPebbling.Main`,
Apache-2.0) to stock Mathlib `SimpleGraph` (`SimpleGraph.Connected`, `SimpleGraph.IsBipartite`,
`SimpleGraph.boxProd`) and Google DeepMind's `FormalConjectures` `PebblingNumber` specification.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0
-/



namespace GrahamPebbling.Bridge

open SimpleGraph BipartiteSquare

/-! ## 1. Mathlib `SimpleGraph` Counterpart of `FormalConjectures` Pebbling Semantics -/

/-- One pebbling move on `G : SimpleGraph V`, matching `PebblingNumberConjecture.IsPebblingMove`
in `FormalConjectures/Wikipedia/PebblingNumberConjecture.lean` verbatim. -/
def Move {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  ∃ v w : V, A v ≥ 2 ∧ G.Adj v w ∧
    B = fun u =>
      if u = w then A u + 1
      else if u = v then A u - 2
      else A u

/-- Reflexive-transitive closure of `Move G`. -/
abbrev ReachRTG {V : Type} [DecidableEq V] (G : SimpleGraph V) (A B : V → ℕ) : Prop :=
  Relation.ReflTransGen (Move G) A B

/-- Set of pebble budgets `n` sufficient to reach every target vertex on `G`. -/
def AdmissibleBudgets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Set ℕ :=
  { n | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ v : V, ∃ D', ReachRTG G D D' ∧ 1 ≤ D' v }

/-- Mathlib `sInf`-based pebbling number matching `PebblingNumberConjecture.PebblingNumber`. -/
noncomputable def pebblingNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf (AdmissibleBudgets G)

/-! ## 2. Universal Non-Vacuity (`AdmissibleBudgets G` is Nonempty on Finite Connected Graphs)

Because `sInf (∅ : Set ℕ) = 0` in Lean/Mathlib, proving a genuine lower bound on `sInf` requires
establishing that `AdmissibleBudgets G` is nonempty for every finite connected graph `G`. -/

theorem reachRTG_push_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (hadj : G.Adj u w) :
    ∀ (k : ℕ) (D : V → ℕ), 2 * k ≤ D u → ∃ D', ReachRTG G D D' ∧ D w + k ≤ D' w
  | 0, D, _ => ⟨D, .refl, by omega⟩
  | k + 1, D, hD => by
      have huw : u ≠ w := G.ne_of_adj hadj
      let D₁ : V → ℕ := fun x =>
        if x = w then D x + 1
        else if x = u then D x - 2
        else D x
      have hmove : Move G D D₁ := ⟨u, w, by omega, hadj, rfl⟩
      have hD₁u : D₁ u = D u - 2 := by simp [D₁, huw]
      have hD₁w : D₁ w = D w + 1 := by simp [D₁]
      obtain ⟨D', hreach, hle⟩ := reachRTG_push_edge hadj k D₁ (by omega)
      exact ⟨D', .head hmove hreach, by omega⟩

theorem reachRTG_push_walk {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (D : V → ℕ),
      2 ^ p.length ≤ D u → ∃ D', ReachRTG G D D' ∧ 1 ≤ D' v
  | _, _, .nil, D, hD => ⟨D, .refl, by simpa using hD⟩
  | u, _, .cons hadj q, D, hD => by
      have hlen : 2 * 2 ^ q.length ≤ D u := by
        simpa [SimpleGraph.Walk.length_cons, Nat.pow_succ, Nat.mul_comm] using hD
      obtain ⟨D₁, hr₁, hw₁⟩ := reachRTG_push_edge hadj (2 ^ q.length) D hlen
      obtain ⟨D', hr₂, hv⟩ := reachRTG_push_walk q D₁ (by omega)
      exact ⟨D', hr₁.trans hr₂, hv⟩

theorem card_mul_two_pow_succ_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    Fintype.card V * 2 ^ Fintype.card V + 1 ∈ AdmissibleBudgets G := by
  intro D hsum v
  have hex : ∃ u : V, 2 ^ Fintype.card V ≤ D u := by
    by_contra hno
    have hlt : ∀ x : V, D x < 2 ^ Fintype.card V :=
      fun x => Nat.lt_of_not_ge (fun hx => hno ⟨x, hx⟩)
    have hle : (∑ x : V, D x) ≤ ∑ _x : V, 2 ^ Fintype.card V :=
      Finset.sum_le_sum (fun x _ => Nat.le_of_lt (hlt x))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  obtain ⟨u, hu⟩ := hex
  obtain ⟨w⟩ := hG.preconnected u v
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hnodup : p.support.Nodup := hp.support_nodup
  have hsupp_le : p.support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  have hplen : p.length ≤ Fintype.card V := by
    have := SimpleGraph.Walk.length_support p
    omega
  have hpow : 2 ^ p.length ≤ D u :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hplen) hu
  exact reachRTG_push_walk p D hpow

theorem admissibleBudgets_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    (AdmissibleBudgets G).Nonempty :=
  ⟨Fintype.card V * 2 ^ Fintype.card V + 1, card_mul_two_pow_succ_mem_admissible G hG⟩

theorem pebblingNum_mem_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) :
    pebblingNum G ∈ AdmissibleBudgets G :=
  Nat.sInf_mem (admissibleBudgets_nonempty G hG)

/-! ## 3. Exact Structural Translation: `BipartiteSquare.Graph` ↔ Mathlib `SimpleGraph` -/

/-- Canonical `Fintype` instance induced by `G.verts` and `G.nodup`. -/
abbrev fintypeOfGraph {V : Type} (G : BipartiteSquare.Graph V) : Fintype V :=
  ⟨⟨G.verts, G.nodup⟩, G.complete⟩

/-- Canonical Mathlib `SimpleGraph V` underlying `G : BipartiteSquare.Graph V`. -/
def toSimpleGraph {V : Type} (G : BipartiteSquare.Graph V) : SimpleGraph V where
  Adj := G.adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨G.irrefl⟩

@[simp]
theorem toSimpleGraph_adj {V : Type} (G : BipartiteSquare.Graph V) (u v : V) :
    (toSimpleGraph G).Adj u v ↔ G.adj u v := Iff.rfl

/-- `toSimpleGraph` commutes with Cartesian / box products (`Cart` ↔ `SimpleGraph.boxProd`). -/
theorem toSimpleGraph_cart {V W : Type} (G : BipartiteSquare.Graph V)
    (H : BipartiteSquare.Graph W) :
    toSimpleGraph (BipartiteSquare.Cart G H) = (toSimpleGraph G □ toSimpleGraph H) := by
  ext p q
  simp only [toSimpleGraph_adj, BipartiteSquare.Cart, SimpleGraph.boxProd_adj]
  tauto

/-- `BipartiteSquare.Walk` induces `SimpleGraph.Reachable`. -/
theorem walk_to_reachable {V : Type} {G : BipartiteSquare.Graph V} {u v : V}
    (hw : BipartiteSquare.Walk G u v) : (toSimpleGraph G).Reachable u v := by
  induction hw with
  | refl x => exact SimpleGraph.Reachable.refl x
  | step hadj _ ih => exact (SimpleGraph.Adj.reachable hadj).trans ih

/-- `BipartiteSquare.Connected` + `[Nonempty V]` gives `(toSimpleGraph G).Connected`. -/
theorem connected_toSimpleGraph {V : Type} [Nonempty V] {G : BipartiteSquare.Graph V}
    (hconn : BipartiteSquare.Connected G) : (toSimpleGraph G).Connected :=
  { preconnected := fun u v => walk_to_reachable (hconn u v) }

/-- `BipartiteSquare.Bipartite` gives Mathlib `(toSimpleGraph G).IsBipartite` (`Colorable 2`). -/
theorem bipartite_toSimpleGraph {V : Type} {G : BipartiteSquare.Graph V}
    (hbip : BipartiteSquare.Bipartite G) : (toSimpleGraph G).IsBipartite := by
  rcases hbip with ⟨col, hcol⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => if col v then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  have hne := hcol u v hadj
  cases hcu : col u <;> cases hcv : col v <;> simp_all

/-- `BipartiteSquare.mass G D` agrees with `∑ v : V, D v` for every `[Fintype V]` instance. -/
theorem sum_eq_mass {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) (D : V → ℕ) :
    (∑ v : V, D v) = BipartiteSquare.mass G D := by
  have huniv : (Finset.univ : Finset V) = G.verts.toFinset := by
    ext x
    simp [G.complete x]
  rw [huniv, List.sum_toFinset D G.nodup]
  rfl

/-- Single pebbling steps coincide (`BipartiteSquare.Step G` ↔ `Move (toSimpleGraph G)`). -/
theorem step_iff_move {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V) (A B : V → ℕ) :
    BipartiteSquare.Step G A B ↔ Move (toSimpleGraph G) A B := by
  constructor
  · intro hs
    cases hs with
    | move u v hadj hge hu hv hother =>
      have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
      refine ⟨u, v, hge, hadj, ?_⟩
      funext w
      by_cases hwv : w = v
      · subst hwv; simp [hv]
      · by_cases hwu : w = u
        · subst hwu; simp [hwv, hu]
        · simp [hwv, hwu, hother w hwu hwv]
  · rintro ⟨u, v, hge, hadj, rfl⟩
    have huv : u ≠ v := (toSimpleGraph G).ne_of_adj hadj
    refine BipartiteSquare.Step.move u v hadj hge ?_ ?_ ?_
    · simp [huv]
    · simp
    · intro w hwu hwv
      simp [hwv, hwu]

/-- Multi-step pebbling reachability coincides (`BipartiteSquare.Reach G` ↔ `ReachRTG`). -/
theorem reach_iff_reachRTG {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V)
    (A B : V → ℕ) :
    BipartiteSquare.Reach G A B ↔ ReachRTG (toSimpleGraph G) A B := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact .refl
    | step hs _ ih => exact .head ((step_iff_move G _ _).mp hs) ih
  · intro hr
    induction hr with
    | refl => exact BipartiteSquare.Reach.refl _
    | tail _ hm ih =>
      exact ih.trans (BipartiteSquare.Reach.single ((step_iff_move G _ _).mpr hm))

/-- Target solvability coincides (`BipartiteSquare.Solves G D t` ↔ `∃ D', ReachRTG ...`). -/
theorem solves_iff_reachRTG {V : Type} [DecidableEq V] (G : BipartiteSquare.Graph V)
    (D : V → ℕ) (t : V) :
    BipartiteSquare.Solves G D t ↔
      ∃ D', ReachRTG (toSimpleGraph G) D D' ∧ 1 ≤ D' t := by
  simp only [BipartiteSquare.Solves, reach_iff_reachRTG]

/-! ## 4. Pebbling Number Bridges (`HasExactPrice` & Losing-Board Lower Bounds) -/

/-- Any losing board `X` of mass `M` on `G` forces every admissible budget `n` to satisfy `M < n`. -/
theorem lt_of_mem_admissible_of_not_solves {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) {X : V → ℕ} {t : V}
    (hlose : ¬ BipartiteSquare.Solves G X t)
    {n : ℕ} (hn : n ∈ AdmissibleBudgets (toSimpleGraph G)) :
    BipartiteSquare.mass G X < n := by
  by_contra hle
  have hle' : n ≤ BipartiteSquare.mass G X := by omega
  rcases BipartiteSquare.exists_subboard_of_le_mass G.verts G.nodup X n hle' with
    ⟨D, hDle, _, hDmass⟩
  have hsum : (∑ v : V, D v) = n := by
    rw [sum_eq_mass G D]
    exact hDmass
  obtain ⟨D', hreach, ht⟩ := hn D hsum t
  have hsolD : BipartiteSquare.Solves G D t :=
    (solves_iff_reachRTG G D t).mpr ⟨D', hreach, ht⟩
  exact hlose (BipartiteSquare.solves_mono hDle hsolD)

/-- If `G` is connected and `X` fails to solve `t`, then `mass G X + 1 ≤ pebblingNum (toSimpleGraph G)`. -/
theorem mass_succ_le_pebblingNum_of_not_solves {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) (hG : (toSimpleGraph G).Connected)
    {X : V → ℕ} {t : V} (hlose : ¬ BipartiteSquare.Solves G X t) :
    BipartiteSquare.mass G X + 1 ≤ pebblingNum (toSimpleGraph G) := by
  have hmem := pebblingNum_mem_admissible (toSimpleGraph G) hG
  have hlt := lt_of_mem_admissible_of_not_solves G hlose hmem
  omega

/-- `BipartiteSquare.HasExactPrice G P` implies `pebblingNum (toSimpleGraph G) = P`. -/
theorem pebblingNum_eq_of_hasExactPrice {V : Type} [Fintype V] [DecidableEq V]
    (G : BipartiteSquare.Graph V) {P : ℕ}
    (hexact : BipartiteSquare.HasExactPrice G P) :
    pebblingNum (toSimpleGraph G) = P := by
  rcases hexact with ⟨_, hupper, ⟨C₀, t₀, hC₀mass, hC₀lose⟩⟩
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · intro D hsum v
    rw [sum_eq_mass G D] at hsum
    exact (solves_iff_reachRTG G D v).mp (hupper D v (by omega))
  · intro n hn
    have hlt := lt_of_mem_admissible_of_not_solves G hC₀lose hn
    omega

/-- Invariant check: `pebblingNum` depends only on the equality of the `SimpleGraph` when the
vertex `Fintype` and `DecidableEq` instances are fixed. -/
theorem pebblingNum_congr {V : Type} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) :
    pebblingNum G₁ = pebblingNum G₂ := by
  subst h; rfl

/-! ## 5. Main Mathlib `SimpleGraph` Disproof Theorems (Appozai 2026, Theorem 1.1) -/

/-- Quantitative Theorem 1.1 of Appozai (2026) translated to stock Mathlib `SimpleGraph`:
for every `L ≥ 2^21`, with `D = (m + 3) * (4 * m^2)` and `m = 2^L - 1`, there exists a finite
connected bipartite simple graph `G` with `π(G) = 2^D` and
`π(G □ G) ≥ 2^(2D) + (3L - 24 * 2^16) * 2^(L - 1)`. -/
theorem appozai_2026_bipartite_square_theorem (L : ℕ) (hL21 : 2 ^ 21 ≤ L) :
    let m := 2 ^ L - 1
    let h := 4 * m ^ 2
    let D := (m + 3) * h
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : G.Connected),
      G.IsBipartite ∧
      pebblingNum G = 2 ^ D ∧
      2 ^ (2 * D) + (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) ≤ pebblingNum (G □ G) := by
  dsimp only
  rcases BipartiteSquare.main_parametric_bipartite_square_disproof L hL21 with
    ⟨hconn, hbip, hexact, hXmass, _, hXlose⟩
  let hL := (BipartiteSquare.L_ge_2pow21_bounds hL21).1
  let J := BipartiteSquare.JGraph L hL
  let instFV : Fintype (BipartiteSquare.JVert L) := fintypeOfGraph J
  have : Nonempty (BipartiteSquare.JVert L) := ⟨BipartiteSquare.p0 L⟩
  let G := toSimpleGraph J
  have hG : G.Connected := connected_toSimpleGraph hconn
  have hGbip : G.IsBipartite := bipartite_toSimpleGraph hbip
  have hπG : pebblingNum G = 2 ^ ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2)) := by
    have h1 := pebblingNum_eq_of_hasExactPrice J hexact
    simpa [G, BipartiteSquare.FParam, BipartiteSquare.DParam,
      BipartiteSquare.hParam, BipartiteSquare.mParam] using h1
  have hCartConn : (toSimpleGraph (BipartiteSquare.Cart J J)).Connected := by
    rw [toSimpleGraph_cart J J]
    exact hG.boxProd hG
  have hXlose' : ¬ BipartiteSquare.Solves (BipartiteSquare.Cart J J)
      (BipartiteSquare.X0 hL) (BipartiteSquare.pD L, BipartiteSquare.pD L) := hXlose
  have hXmass' : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) =
      BipartiteSquare.FParam L * BipartiteSquare.FParam L +
        (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L - 1 := hXmass
  have hπSq : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) + 1 ≤
      pebblingNum (G □ G) := by
    rw [← pebblingNum_congr (toSimpleGraph_cart J J)]
    exact mass_succ_le_pebblingNum_of_not_solves (BipartiteSquare.Cart J J) hCartConn hXlose'
  refine ⟨BipartiteSquare.JVert L, instFV, inferInstance, G, hG, hGbip, hπG, ?_⟩
  have hF : 1 ≤ BipartiteSquare.FParam L := BipartiteSquare.two_pow_pos _
  have hFF : 1 ≤ BipartiteSquare.FParam L * BipartiteSquare.FParam L := by
    simpa using Nat.mul_le_mul hF hF
  have h1 : BipartiteSquare.mass (BipartiteSquare.Cart J J) (BipartiteSquare.X0 hL) + 1 =
      BipartiteSquare.FParam L * BipartiteSquare.FParam L +
        (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L := by
    omega
  have hsq : BipartiteSquare.FParam L * BipartiteSquare.FParam L =
      2 ^ (2 * ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2))) := by
    unfold BipartiteSquare.FParam BipartiteSquare.DParam BipartiteSquare.hParam BipartiteSquare.mParam
    rw [← Nat.pow_add, Nat.two_mul]
  have hrem : (3 * L - 24 * BipartiteSquare.UParam) * BipartiteSquare.BParam L =
      (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := rfl
  rw [h1, hsq, hrem] at hπSq
  exact hπSq

/-- Unbounded additive violation of Graham's pebbling inequality on Cartesian squares of
finite connected bipartite graphs: for every `K : ℕ`, `π(G)^2 + K < π(G □ G)`. -/
theorem bipartite_square_unbounded_excess (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : G.Connected),
      G.IsBipartite ∧
      pebblingNum G * pebblingNum G + K < pebblingNum (G □ G) := by
  let L := K + 1 + 2 ^ 21
  have hL21 : 2 ^ 21 ≤ L := by omega
  obtain ⟨V, instFV, instDec, G, hG, hbip, hπG, hπSq⟩ :=
    appozai_2026_bipartite_square_theorem L hL21
  refine ⟨V, instFV, instDec, G, hG, hbip, ?_⟩
  have hsq : pebblingNum G * pebblingNum G =
      2 ^ (2 * ((2 ^ L - 1 + 3) * (4 * (2 ^ L - 1) ^ 2))) := by
    rw [hπG, ← Nat.pow_add, Nat.two_mul]
  have hB : 1 ≤ 2 ^ (L - 1) := BipartiteSquare.two_pow_pos _
  have hgap : K + 1 ≤ (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := by
    have h1 : K + 1 ≤ 3 * L - 24 * 2 ^ 16 := by omega
    calc K + 1 = (K + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (3 * L - 24 * 2 ^ 16) * 2 ^ (L - 1) := Nat.mul_le_mul h1 hB
  omega

/-- Refutation of Graham's pebbling conjecture (`pebbling_number_conjecture` in
`FormalConjectures/Wikipedia/PebblingNumberConjecture.lean`). -/
theorem pebbling_number_conjecture_false :
    ¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : G.Connected) (_ : H.Connected),
      pebblingNum (G □ H) ≤ pebblingNum G * pebblingNum H := by
  intro hall
  obtain ⟨V, instFV, instDec, G, hG, _, hlt⟩ := bipartite_square_unbounded_excess 0
  have hle := @hall V V instDec instFV instFV instDec G G hG hG
  omega

end GrahamPebbling.Bridge


open GrahamPebbling.Bridge
open OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra

private theorem sameMoves {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    Move G = PebbleMove G := by
  funext A B
  apply propext
  have stepEq (u v : V) :
      (fun x => if x = v then A x + 1 else if x = u then A x - 2 else A x) =
      Function.update (Function.update A u (A u - 2)) v (A v + 1) := by
    funext x
    by_cases h : x = v
    · subst x
      simp
    rw [Function.update_of_ne h, if_neg h]
    by_cases k : x = u
    · subst x
      simp
    rw [Function.update_of_ne k, if_neg k]
  constructor
  · rintro ⟨u, v, h, e, rfl⟩
    exact ⟨u, v, e, h, stepEq u v⟩
  · rintro ⟨u, v, e, h, rfl⟩
    exact ⟨u, v, h, e, (stepEq u v).symm⟩

private theorem samePrice {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    pebblingNum G = pebblingNumber G := by
  unfold pebblingNum AdmissibleBudgets ReachRTG
  rw [sameMoves]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_graham_s_pebbling_conjecture_on_the_pebbling_number_of_cartesian_products_of_gra.main) := by
  intro h
  apply pebbling_number_conjecture_false
  intro V W _ _ _ _ G H hG hH
  rw [samePrice, samePrice, samePrice]
  exact h V W G H hG hH
