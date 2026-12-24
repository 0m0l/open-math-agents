import OMAReductions.R_wp_bipartite_graph_R1

/-
Adapted from Matthew J. Colbrook and Catherine Drysdale,
Crown graphs maximise the representation number of bipartite graphs,
https://github.com/miinadietrich/crown_graphs_maximise at
f7496aebabdac7ec8c64ce8f0e14072e8038bd5a (Apache-2.0).
The paired-word construction follows Mozhui and Krishna (arXiv:2506.01057v1),
and the problem statement and reduction R1 follow @sntntHb and the authors of
wp-bipartite-graph.R1 and its proved siblings H1, H2, and H4.

Summary of changes relative to the Apache-2.0 donor repository:
- Selected and combined the pure-math paired-word, orientation, odd-part,
  padding, and graph-assembly modules (Definitions, Words, Ranks, Orders,
  Blocks, Arithmetic tail/ceiling lemmas, Counting, Orientations,
  BalancedLarge, Baseline, SpecialRows, OddRanks, OddSelection, OddGraphs,
  GraphPadding, PairingWords, GraphAssembly) into a single self-contained file
  without #print commands or disallowed set_option settings.
- Replaced the donor's 12 quotient-matching modules (for k = 5, 6, 7) and
  70 MB LRAT/RUP certificate (for k = 4) with a self-contained elementary
  combinatorial proof (Crown.BalancedMid) using direct ordered-pairing
  injections, Mantel's theorem on triangle-free zero-set disjointness graphs,
  and pair-charging of central triples.
- Replaced the donor's 22.9 MB LRAT SAT certificate (for k = 3, the 6x6 case)
  with a compact 92 KiB S6-symmetry lockstep DAG (Crown.BalancedThree) using a
  balanced binary tree of 1,102 nodes and a balanced BST of 759 minimal
  p0-infeasibility cores, verified via bounded kernel reduction.
- Connected Crown.GraphAssembly.graph_bound to OMA.R_wp_bipartite_graph_R1.H3.

Crown graph representation bounds
Copyright 2026 Matthew J. Colbrook and Catherine Drysdale.

The proof development uses Lean, its standard library, mathlib and the
dependencies identified in lean/lake-manifest.json. These dependencies retain
their respective copyright notices and licences.

The paired word construction follows the construction of Mozhui and Krishna,
as developed in the accompanying paper by Colbrook and Drysdale.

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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

private theorem crownChainSegment {V : Type*} {r : V → V → Prop} {u w : List V}
    (h : w.IsChain r) (hs : u <:+: w) : u.IsChain r := by
  obtain ⟨a, b, rfl⟩ := hs
  exact h.left_of_append.right_of_append

/- Source module Crown.Definitions -/
namespace Crown

def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b

def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)

def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k

def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)

def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w

def quarterCeil (n : ℕ) : ℕ := (n + 3) / 4

end Crown

/- Source module Crown.Words -/
namespace Crown

variable {V : Type*} [DecidableEq V]

theorem restrictPair_comm (w : List V) (a b : V) :
    restrictPair w a b = restrictPair w b a := by
  simp [restrictPair, or_comm]

theorem alternates_comm (w : List V) (a b : V) :
    Alternates w a b ↔ Alternates w b a := by
  rw [Alternates, Alternates, restrictPair_comm]

theorem restrictPair_append (u w : List V) (a b : V) :
    restrictPair (u ++ w) a b = restrictPair u a b ++ restrictPair w a b := by
  simp [restrictPair]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem alternates_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, List.isChain_map, hf.ne_iff]


theorem not_alternates_of_repeat {w : List V} {a b x : V}
    (h : [x, x] <:+: restrictPair w a b) : ¬Alternates w a b := by
  intro hc
  have hx := crownChainSegment hc h
  simp at hx


theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternates_map e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))



def restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem map_restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) :
    (restrictVertices p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold restrictVertices
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem restrictPair_filter (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem alternates_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (restrictVertices p w) a b ↔ Alternates w a.val b.val := by
  rw [← alternates_map Subtype.val Subtype.val_injective, map_restrictVertices]
  simp only [Alternates, restrictPair_filter p w a.val b.val a.property b.property]

theorem count_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (restrictVertices p w).count a = w.count a.val := by
  rw [← List.count_map_of_injective (restrictVertices p w) Subtype.val
    Subtype.val_injective, map_restrictVertices]
  exact List.count_filter (by simp [a.property])


theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (restrictVertices p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (count_restrictVertices p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (restrictVertices p w) =
        @List.count _ Subtype.instBEq a (restrictVertices p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [alternates_restrictVertices]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem kRepresentable_induce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨restrictVertices p w, represents_induce hw p⟩



theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := kRepresentable_induce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)



end Crown

/- Source module Crown.Ranks -/
namespace Crown.Ranks

universe u v w
variable {I : Type u} {V : Type v} {X : Type w}

abbrev InitialRow (I : Type u) := I → Option (Fin 3)
abbrev CompletedRow (I : Type u) := I → Fin 5

variable {ρ σ : InitialRow I} {r : CompletedRow I}

def prescribed (u : Fin 3) : Fin 5 := ⟨u.val + 1, by omega⟩

def completeEntry (a : Option (Fin 3)) (t : Bool) : Fin 5 :=
  match a with
  | none => if t then 4 else 0
  | some u => prescribed u

def complete (ρ : InitialRow I) (t : Bool) : CompletedRow I :=
  fun i => completeEntry (ρ i) t

def Completes (ρ : InitialRow I) (r : CompletedRow I) : Prop :=
  ∀ i, match ρ i with
  | none => r i = 0 ∨ r i = 4
  | some u => r i = prescribed u

def StrictBelow (r s : CompletedRow I) : Prop := ∀ i, r i < s i

def PotentialEntry (a b : Option (Fin 3)) : Prop :=
  ∀ u v : Fin 3, a = some u → b = some v → u < v

def PotentialBelow (ρ σ : InitialRow I) : Prop :=
  ∀ i, PotentialEntry (ρ i) (σ i)

def Fixed (ρ : InitialRow I) : Prop := ∀ i, ρ i ≠ none

def HasStar (ρ : InitialRow I) : Prop := ∃ i, ρ i = none

def OneStar (ρ : InitialRow I) : Prop :=
  ∃ j, ρ j = none ∧ ∀ i, ρ i = none → i = j

def MultiStar (ρ : InitialRow I) : Prop :=
  ∃ i j, i ≠ j ∧ ρ i = none ∧ ρ j = none

theorem complete_completes (ρ : InitialRow I) (t : Bool) :
    Completes ρ (complete ρ t) := by
  intro i
  cases h : ρ i with
  | none => cases t <;> simp [complete, completeEntry, h]
  | some u => simp [complete, completeEntry, h]

/-- The coordinate truth table, including the case of two coincident stars. -/
theorem completeEntry_lt_iff :
    ∀ (a b : Option (Fin 3)) (t u : Bool),
      completeEntry a t < completeEntry b u ↔
        PotentialEntry a b ∧ (a = none → t = false) ∧
          (b = none → u = true) := by
  intro a b t u
  cases a with
  | none =>
    cases b with
    | none => cases t <;> cases u <;> unfold PotentialEntry <;> decide
    | some v => fin_cases v <;> cases t <;> cases u <;> unfold PotentialEntry <;> decide
  | some w =>
    cases b with
    | none => fin_cases w <;> cases t <;> cases u <;> unfold PotentialEntry <;> decide
    | some v => fin_cases w <;> fin_cases v <;> cases t <;> cases u <;> unfold PotentialEntry <;> decide

/-- Strict comparison between uniformly completed rows. -/
theorem strictBelow_complete_iff (ρ σ : InitialRow I) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔
      PotentialBelow ρ σ ∧ (HasStar ρ → t = false) ∧
        (HasStar σ → u = true) := by
  constructor
  · intro h
    refine ⟨fun i => ((completeEntry_lt_iff _ _ _ _).mp (h i)).1, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.1 hi
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.2 hi
  · rintro ⟨h, ht, hu⟩ i
    exact (completeEntry_lt_iff _ _ _ _).mpr
      ⟨h i, fun hi => ht ⟨i, hi⟩, fun hi => hu ⟨i, hi⟩⟩

theorem fixed_not_hasStar (h : Fixed ρ) : ¬ HasStar ρ := by
  rintro ⟨i, hi⟩
  exact h i hi

theorem oneStar_hasStar (h : OneStar ρ) : HasStar ρ := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi⟩

/-- A fixed row has a unique completion. -/
theorem fixed_completion_unique (hρ : Fixed ρ) (hr : Completes ρ r) (t : Bool) :
    r = complete ρ t := by
  funext i
  cases hi : ρ i with
  | none => exact False.elim (hρ i hi)
  | some u => simpa [complete, completeEntry, hi] using hr i

/-- Every completion of a one-star row is represented by its Boolean variable. -/
theorem oneStar_completion_coverage (hρ : OneStar ρ) (hr : Completes ρ r) :
    ∃ t : Bool, r = complete ρ t := by
  obtain ⟨j, hj, hu⟩ := hρ
  have hstar : r j = 0 ∨ r j = 4 := by simpa [hj] using hr j
  rcases hstar with hz | hf
  · refine ⟨false, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hz
    | some u => simpa [complete, completeEntry, hi] using hr i
  · refine ⟨true, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hf
    | some u => simpa [complete, completeEntry, hi] using hr i

/-- The first line of the manuscript's Boolean constraint table. -/
theorem fixed_fixed_comparison (hρ : Fixed ρ) (hσ : Fixed σ) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔ PotentialBelow ρ σ := by
  simp [strictBelow_complete_iff, fixed_not_hasStar hρ, fixed_not_hasStar hσ]

/-- The second line of the table: the lower row's star must receive 4. -/
theorem oneStar_fixed_constraint (hρ : OneStar ρ) (hσ : Fixed σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ t = true := by
  have hs := oneStar_hasStar hρ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hσ, false_implies, and_true, true_and]
  cases t <;> decide

/-- The third line of the table: the upper row's star must receive 0. -/
theorem fixed_oneStar_constraint (hρ : Fixed ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ u = false := by
  have hs := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hρ, false_implies, true_and]
  cases u <;> decide

/-- The fourth line of the table, without a distinct-star-coordinate assumption. -/
theorem oneStar_oneStar_constraint (hρ : OneStar ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ (u = true → t = true) := by
  have hsρ := oneStar_hasStar hρ
  have hsσ := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hsρ, hsσ, true_implies, true_and]
  cases t <;> cases u <;> decide

/-- A completed row containing both extremes cannot compare with any row. -/
theorem extremes_incomparable (r : CompletedRow I)
    (hz : ∃ i, r i = 0) (hf : ∃ i, r i = 4) (s : CompletedRow I) :
    ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hf
  constructor
  · intro h
    have hlt := h j
    rw [hj] at hlt
    have hb := (s j).isLt
    change 4 < (s j).val at hlt
    omega
  · intro h
    have hlt := h i
    rw [hi] at hlt
    change (s i).val < 0 at hlt
    omega

/-- L09: a row with at least two stars admits a universally incomparable completion. -/
theorem multiStar_completion (ρ : InitialRow I) (h : MultiStar ρ) :
    ∃ r : CompletedRow I, Completes ρ r ∧
      ∀ s : CompletedRow I, ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h
  let r : CompletedRow I := fun a =>
    if a = j then 4 else completeEntry (ρ a) false
  refine ⟨r, ?_, ?_⟩
  · intro a
    by_cases ha : a = j
    · subst a
      simp [r, hj]
    · cases he : ρ a with
      | none => simp [r, ha, he, completeEntry]
      | some u => simp [r, ha, he, completeEntry]
  · intro s
    apply extremes_incomparable r
    · exact ⟨i, by simp [r, hij, hi, completeEntry]⟩
    · exact ⟨j, by simp [r]⟩

/-- Four prescribed ranks cannot increase strictly within one coordinate. -/
theorem no_four_prescribed (a b c d : Fin 3) :
    ¬ (a < b ∧ b < c ∧ c < d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [Fin.lt_def]
  omega

/-- Three strictly increasing prescribed ranks are exactly 1,2,3 in manuscript notation. -/
theorem three_prescribed_values (a b c : Fin 3) (hab : a < b) (hbc : b < c) :
    a.val = 0 ∧ b.val = 1 ∧ c.val = 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [Fin.lt_def] at hab hbc
  omega

theorem no_four_nonstar (a b c d : InitialRow I) (i : I)
    (ha : a i ≠ none) (hb : b i ≠ none) (hc : c i ≠ none) (hd : d i ≠ none)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  cases ea : a i with
  | none => exact ha ea
  | some av =>
    cases eb : b i with
    | none => exact hb eb
    | some bv =>
      cases ec : c i with
      | none => exact hc ec
      | some cv =>
        cases ed : d i with
        | none => exact hd ed
        | some dv =>
          exact no_four_prescribed av bv cv dv
            ⟨hab i av bv ea eb, hbc i bv cv eb ec, hcd i cv dv ec ed⟩

/-- At least four coordinates leave one outside any three specified coordinates. -/
theorem coordinate_avoiding_three (hk : 4 ≤ k) (a b c : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b ∨ i = c := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    by_cases hb : i = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (Classical.byContradiction (fun hc => hn ⟨i, ha, hb, hc⟩)))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2 h3
  omega

/-- The long-path impossibility used in L13: a fixed row cannot be followed
by three one-star rows in an increasing potential chain when k ≥ 4. -/
theorem no_fixed_three_star_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : OneStar d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨id, _, hud⟩ := hd
  obtain ⟨i, hib, hic, hid⟩ := coordinate_avoiding_three hk ib ic id
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h))
    (fun h => hid (hud i h)) hab hbc hcd

/-- The two-intermediate-row impossibility used in L13. -/
theorem no_fixed_two_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic, _⟩ := coordinate_avoiding_three hk ib ic ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem no_three_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : OneStar a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ia, _, hua⟩ := ha
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hia, hib, hic⟩ := coordinate_avoiding_three hk ia ib ic
  exact no_four_nonstar a b c d i
    (fun h => hia (hua i h)) (fun h => hib (hub i h))
    (fun h => hic (huc i h)) (hd i) hab hbc hcd

/-! The abstract implication-closure argument used by the finite test. -/

/-- Closure of the directly forced-1 variables under directed implications. -/
inductive Forced (one : X → Prop) (edge : X → X → Prop) : X → Prop
  | seed {x} : one x → Forced one edge x
  | step {x y} : Forced one edge x → edge x y → Forced one edge y

def ValidChoice (one zero : X → Prop) (edge : X → X → Prop) (t : X → Bool) : Prop :=
  (∀ x, one x → t x = true) ∧ (∀ x, zero x → t x = false) ∧
    (∀ x y, edge x y → t x = true → t y = true)

theorem forced_true (h : ValidChoice one zero edge t) (hf : Forced one edge x) :
    t x = true := by
  induction hf with
  | seed ho => exact h.1 _ ho
  | step _ he ih => exact h.2.2 _ _ he ih

/-- L11's implication-closure criterion; it holds without a finiteness restriction.
The separate obstruction from a fixed/fixed pair is handled by the rank table. -/
theorem choice_exists_iff (one zero : X → Prop) (edge : X → X → Prop) :
    (∃ t, ValidChoice one zero edge t) ↔
      ¬ ∃ x, Forced one edge x ∧ zero x := by
  classical
  constructor
  · rintro ⟨t, ht⟩ ⟨x, hf, hz⟩
    have htrue := forced_true ht hf
    have hfalse := ht.2.1 x hz
    simp [htrue] at hfalse
  · intro hn
    let t : X → Bool := fun x => decide (Forced one edge x)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro x hx
      exact decide_eq_true (Forced.seed hx)
    · intro x hx
      apply decide_eq_false
      intro hf
      exact hn ⟨x, hf, hx⟩
    · intro x y he hx
      have hf : Forced one edge x := of_decide_eq_true hx
      exact decide_eq_true (Forced.step hf he)

def DirectOne (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ u, Fixed (rows u) ∧ PotentialBelow (rows b) (rows u)

def DirectZero (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ l, Fixed (rows l) ∧ PotentialBelow (rows l) (rows b)

def Implies (rows : V → InitialRow I) (b c : V) : Prop :=
  OneStar (rows b) ∧ OneStar (rows c) ∧ PotentialBelow (rows c) (rows b)

/-- With k ≥ 4, every forced variable is direct or one implication from direct. -/
theorem forced_short (hk : 4 ≤ k) (rows : V → InitialRow (Fin k))
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨
      (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
        PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed_chain hk (rows y) (rows x)
        (rows c) (rows u) he.2.1 he.1 hc hu he.2.2 hxc hcu)

/-- L12's implication part: a contradictory closure contains a direct conflict. -/
theorem forced_zero_iff_direct (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short hk rows hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed_chain hk (rows l) (rows b)
        (rows c) (rows u) hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem rank_choice_exists_iff (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t) ↔
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [choice_exists_iff, forced_zero_iff_direct hk rows]

def Feasible (rows : V → InitialRow I) : Prop :=
  ∃ r : V → CompletedRow I, (∀ b, Completes (rows b) (r b)) ∧
    ∀ b c, ¬ StrictBelow (r b) (r c)

/-- With a nonempty coordinate type, including equal row indices in `Feasible`
is equivalent to the manuscript's restriction to distinct vertices. -/
theorem feasible_iff_distinct [Nonempty I] (rows : V → InitialRow I) :
    Feasible rows ↔ ∃ r : V → CompletedRow I,
      (∀ b, Completes (rows b) (r b)) ∧
        ∀ b c, b ≠ c → ¬ StrictBelow (r b) (r c) := by
  constructor
  · rintro ⟨r, hr, hn⟩
    exact ⟨r, hr, fun b c _ => hn b c⟩
  · rintro ⟨r, hr, hn⟩
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hbc : b = c
    · subst c
      obtain ⟨i⟩ := ‹Nonempty I›
      exact Nat.lt_irrefl _ (hlt i)
    · exact hn b c hbc hlt

def NoFixedPair (rows : V → InitialRow I) : Prop :=
  ∀ b c, Fixed (rows b) → Fixed (rows c) → ¬ PotentialBelow (rows b) (rows c)

theorem fixed_or_oneStar_of_not_multiStar (ρ : InitialRow I) (h : ¬ MultiStar ρ) :
    Fixed ρ ∨ OneStar ρ := by
  classical
  by_cases hs : HasStar ρ
  · obtain ⟨j, hj⟩ := hs
    refine Or.inr ⟨j, hj, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun hij => h ⟨i, j, hij, hi, hj⟩)
  · exact Or.inl (fun i hi => hs ⟨i, hi⟩)

/-- L09--L11 combined: the rank completion problem is exactly its Boolean system
together with the absence of fixed-pair obstructions. -/
theorem feasible_iff_constraints (rows : V → InitialRow I) :
    Feasible rows ↔ NoFixedPair rows ∧
      ∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t := by
  classical
  constructor
  · rintro ⟨r, hr, hn⟩
    have hp : NoFixedPair rows := by
      intro b c hb hc hbc
      apply hn b c
      rw [fixed_completion_unique hb (hr b) false,
        fixed_completion_unique hc (hr c) false]
      exact (fixed_fixed_comparison hb hc false false).mpr hbc
    let t : V → Bool := fun b =>
      if h : OneStar (rows b) then
        Classical.choose (oneStar_completion_coverage h (hr b)) else false
    have ht : ∀ b, OneStar (rows b) → r b = complete (rows b) (t b) := by
      intro b hb
      simp only [t, dif_pos hb]
      exact Classical.choose_spec (oneStar_completion_coverage hb (hr b))
    refine ⟨hp, t, ?_, ?_, ?_⟩
    · rintro b ⟨hb, u, hu, hbu⟩
      apply (oneStar_fixed_constraint hb hu hbu (t b) false).mp
      rw [← ht b hb, ← fixed_completion_unique hu (hr u) false]
      exact hn b u
    · rintro b ⟨hb, l, hl, hlb⟩
      apply (fixed_oneStar_constraint hl hb hlb false (t b)).mp
      rw [← fixed_completion_unique hl (hr l) false, ← ht b hb]
      exact hn l b
    · rintro b c ⟨hb, hc, hcb⟩ hbt
      apply (oneStar_oneStar_constraint hc hb hcb (t c) (t b)).mp _ hbt
      rw [← ht c hc, ← ht b hb]
      exact hn c b
  · rintro ⟨hp, t, ht⟩
    let r : V → CompletedRow I := fun b =>
      if h : MultiStar (rows b) then Classical.choose (multiStar_completion (rows b) h)
      else complete (rows b) (t b)
    have hr : ∀ b, Completes (rows b) (r b) := by
      intro b
      by_cases hb : MultiStar (rows b)
      · simpa only [r, dif_pos hb] using
          (Classical.choose_spec (multiStar_completion (rows b) hb)).1
      · simpa only [r, dif_neg hb] using complete_completes (rows b) (t b)
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hb : MultiStar (rows b)
    · have hi := (Classical.choose_spec (multiStar_completion (rows b) hb)).2 (r c)
      exact hi.1 (by simpa only [r, dif_pos hb] using hlt)
    by_cases hc : MultiStar (rows c)
    · have hi := (Classical.choose_spec (multiStar_completion (rows c) hc)).2 (r b)
      exact hi.2 (by simpa only [r, dif_pos hc] using hlt)
    have hcomp : StrictBelow (complete (rows b) (t b)) (complete (rows c) (t c)) := by
      simpa only [r, dif_neg hb, dif_neg hc] using hlt
    obtain ⟨hpot, htb, htc⟩ := (strictBelow_complete_iff _ _ _ _).mp hcomp
    rcases fixed_or_oneStar_of_not_multiStar (rows b) hb with hbf | hbs
    · rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · exact hp b c hbf hcf hpot
      · have hzero := ht.2.1 c ⟨hcs, b, hbf, hpot⟩
        have hone := htc (oneStar_hasStar hcs)
        simp [hzero] at hone
    · have hzero := htb (oneStar_hasStar hbs)
      rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · have hone := ht.1 b ⟨hbs, c, hcf, hpot⟩
        simp [hzero] at hone
      · have hone := ht.2.2 c b ⟨hcs, hbs, hpot⟩ (htc (oneStar_hasStar hcs))
        simp [hzero] at hone

/-- L12: complete obstruction classification for arbitrary rank families, k ≥ 4. -/
theorem feasible_iff_no_obstructions (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    Feasible rows ↔ NoFixedPair rows ∧
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, rank_choice_exists_iff hk rows]

/-- The rank pattern in the central row obstruction is forced: off its star,
the lower, central and upper prescribed ranks are exactly 1,2,3. -/
theorem central_triple_values (l c u : InitialRow I) (j : I)
    (hl : Fixed l) (hc : OneStar c) (hu : Fixed u) (hj : c j = none)
    (hlc : PotentialBelow l c) (hcu : PotentialBelow c u) :
    ∀ i, i ≠ j → l i = some 0 ∧ c i = some 1 ∧ u i = some 2 := by
  obtain ⟨j', _, huniq⟩ := hc
  intro i hij
  have hc' : c i ≠ none := fun he => hij ((huniq i he).trans (huniq j hj).symm)
  cases el : l i with
  | none => exact False.elim (hl i el)
  | some lv =>
    cases ec : c i with
    | none => exact False.elim (hc' ec)
    | some cv =>
      cases eu : u i with
      | none => exact False.elim (hu i eu)
      | some uv =>
        obtain ⟨h0, h1, h2⟩ := three_prescribed_values lv cv uv
          (hlc i lv cv el ec) (hcu i cv uv ec eu)
        exact ⟨congrArg some (Fin.ext h0),
          congrArg some (Fin.ext h1), congrArg some (Fin.ext h2)⟩


end Crown.Ranks

/- Source module Crown.Orders -/
namespace Crown.Orders

open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def enumeration : List V := (Finset.univ : Finset V).toList

theorem mem_enumeration (b : V) : b ∈ enumeration (V := V) := by
  simp [enumeration]

theorem enumeration_nodup : (enumeration (V := V)).Nodup := Finset.nodup_toList _

noncomputable def sortByKey {K : Type*} [LinearOrder K] (key : V → K) : List V :=
  (enumeration (V := V)).mergeSort (fun b c => key b ≤ key c)

theorem sortByKey_perm {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Perm enumeration := List.mergeSort_perm _ _

theorem sortByKey_nodup {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Nodup := (sortByKey_perm key).nodup_iff.mpr enumeration_nodup

theorem mem_sortByKey {K : Type*} [LinearOrder K] (key : V → K) (b : V) :
    b ∈ sortByKey key := (sortByKey_perm key).mem_iff.mpr (mem_enumeration b)

theorem sortByKey_pairwise {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Pairwise (fun b c => key b ≤ key c) := by
  let rel : V → V → Prop := fun b c => key b ≤ key c
  let : IsTrans V rel := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel enumeration

variable [DecidableEq V]

def Before (l : List V) (b c : V) : Prop := l.idxOf b < l.idxOf c

theorem key_le_of_before {K : Type*} [LinearOrder K] (key : V → K)
    (h : Before (sortByKey key) b c) : key b ≤ key c := by
  have hb := List.idxOf_lt_length_iff.mpr (mem_sortByKey key b)
  have hc := List.idxOf_lt_length_iff.mpr (mem_sortByKey key c)
  have hs := List.pairwise_iff_getElem.mp (sortByKey_pairwise key)
    _ _ hb hc h
  simpa using hs

omit [Fintype V] in
theorem before_or_before (l : List V) (hb : b ∈ l) (_hc : c ∈ l) (hbc : b ≠ c) :
    Before l b c ∨ Before l c b := by
  have hn : l.idxOf b ≠ l.idxOf c := fun h => hbc ((List.idxOf_inj hb).mp h)
  exact lt_or_gt_of_ne hn

variable {k : ℕ}

def rankSum (r : V → Ranks.CompletedRow (Fin k)) (b : V) : ℕ :=
  ∑ i, (r b i).val

noncomputable def firstKey (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) (b : V) :
    ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  toLex ((r b z).val, toLex (OrderDual.toDual (rankSum r b), enumeration.idxOf b))

noncomputable def firstOrder (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) : List V :=
  sortByKey (firstKey r z)

noncomputable def laterKey (r : V → Ranks.CompletedRow (Fin k))
    (z i : Fin k) (b : V) : ℕ ×ₗ ℕᵒᵈ :=
  toLex ((r b i).val, OrderDual.toDual ((firstOrder r z).idxOf b))

noncomputable def orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) : List V :=
  if i = z then firstOrder r z else sortByKey (laterKey r z i)

theorem orders_nodup (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) :
    (orders r z i).Nodup := by
  unfold orders firstOrder
  split <;> apply sortByKey_nodup

theorem mem_orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) (b : V) :
    b ∈ orders r z i := by
  unfold orders firstOrder
  split <;> apply mem_sortByKey

theorem first_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k)
    (h : Before (firstOrder r z) b c) :
    (r b z).val ≤ (r c z).val ∧
      ((r b z).val = (r c z).val → rankSum r c ≤ rankSum r b) := by
  have hh := key_le_of_before (firstKey r z) h
  have hh' := Prod.Lex.toLex_le_toLex'.mp hh
  refine ⟨hh'.1, ?_⟩
  intro he
  have hh'' := Prod.Lex.toLex_le_toLex'.mp (hh'.2 he)
  exact hh''.1

theorem later_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (sortByKey (laterKey r z i)) b c) :
    (r b i).val ≤ (r c i).val ∧
      ((r b i).val = (r c i).val →
        (firstOrder r z).idxOf c ≤ (firstOrder r z).idxOf b) := by
  exact Prod.Lex.toLex_le_toLex'.mp (key_le_of_before (laterKey r z i) h)

theorem coordinate_mono (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (orders r z i) b c) : r b i ≤ r c i := by
  by_cases hi : i = z
  · subst i
    have h' : Before (firstOrder r z) b c := by simpa [orders] using h
    exact (first_key_consequences r z h').1
  · have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h
    exact (later_key_consequences r z i h').1

/-- Constant relative order in all constructed permutations forces a strict
all-coordinate comparison. The strict sum argument needs a second coordinate. -/
theorem all_before_strict (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (z : Fin k) (h : ∀ i, Before (orders r z i) b c) : Ranks.StrictBelow (r b) (r c) := by
  have hz : Before (firstOrder r z) b c := by simpa [orders] using h z
  have hle : ∀ i, (r b i).val ≤ (r c i).val := fun i => coordinate_mono r z i (h i)
  have hstrict : ∀ i, i ≠ z → (r b i).val < (r c i).val := by
    intro i hi
    have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h i
    have he := (later_key_consequences r z i h').2
    change (firstOrder r z).idxOf b < (firstOrder r z).idxOf c at hz
    have hneq : (r b i).val ≠ (r c i).val := fun hh => (not_le_of_gt hz) (he hh)
    exact lt_of_le_of_ne (hle i) hneq
  have hzlt : (r b z).val < (r c z).val := by
    have hneq : (r b z).val ≠ (r c z).val := by
      intro he
      have hsumle := (first_key_consequences r z hz).2 he
      have hother : ∃ i : Fin k, i ≠ z := by
        by_cases hz0 : z = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hz0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
      obtain ⟨i, hi⟩ := hother
      have hsumlt : rankSum r b < rankSum r c :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
      exact (not_le_of_gt hsumlt) hsumle
    exact lt_of_le_of_ne (hle z) hneq
  intro i
  by_cases hi : i = z
  · simpa [hi] using hzlt
  · exact hstrict i hi

/-- L04: actual permutations, nondecreasing in their own coordinates, with both
relative orders for each distinct pair. -/
theorem coordinate_orders (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (hn : ∀ b c, b ≠ c → ¬ Ranks.StrictBelow (r b) (r c)) :
    ∃ π : Fin k → List V,
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨orders r z, fun i => ⟨orders_nodup r z i, mem_orders r z i⟩,
    fun i b c h => coordinate_mono r z i h, ?_⟩
  have hex : ∀ b c, b ≠ c → ∃ i, Before (orders r z i) b c := by
    intro b c hbc
    by_contra! hnone
    have hall : ∀ i, Before (orders r z i) c b := by
      intro i
      exact (before_or_before _ (mem_orders r z i b) (mem_orders r z i c) hbc).resolve_left
        (hnone i)
    exact hn c b (Ne.symm hbc) (all_before_strict hk r z hall)
  intro b c hbc
  exact ⟨hex b c hbc, hex c b (Ne.symm hbc)⟩

/-- A feasible initial rank family supplies all rank and permutation data used
by the block construction, without an extra ordering hypothesis. -/
theorem feasible_coordinate_orders (hk : 2 ≤ k)
    (rows : V → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    ∃ (r : V → Ranks.CompletedRow (Fin k)) (π : Fin k → List V),
      (∀ b, Ranks.Completes (rows b) (r b)) ∧
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨π, hπ, hm, hb⟩ := coordinate_orders hk r (fun b c _ => hn b c)
  exact ⟨r, π, hr, hπ, hm, hb⟩


end Crown.Orders

/- Source module Crown.Blocks -/
/-!
# The explicit five-gap word

The alphabet is the disjoint union of the paired part `Fin k × Bool` and
the other vertex part `B`.  Boolean `false` labels x and `true` labels y.
The definitions below are literally the words W_i, D_i and their concatenation
from equations (2.3)--(2.4) of the Colbrook–Drysdale manuscript, with zero-based
indices. The construction adapts the method of Mozhui and Krishna, Section 2,
*On the conjecture of the representation number of bipartite graphs*
(arXiv:2506.01057v1), as developed in that manuscript.
-/

namespace Crown.Blocks

open scoped BigOperators

variable {k : ℕ} {B : Type*} [DecidableEq B]

abbrev Alphabet (k : ℕ) (B : Type*) := Sum (Fin k × Bool) B

-- Use the equality test chosen by `Crown.Uniform`, including on the sum type.
local instance : BEq (Alphabet k B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Alphabet k B) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def x (i : Fin k) : Alphabet k B := Sum.inl (i, false)
def y (i : Fin k) : Alphabet k B := Sum.inl (i, true)

def gap (rank : B → Fin 5) (π : List B) (j : Fin 5) : List (Alphabet k B) :=
  (π.filter fun b => rank b = j).map Sum.inr

def block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    List (Alphabet k B) :=
  gap (fun b => r b i) (π i) 0 ++ [x i] ++
  gap (fun b => r b i) (π i) 1 ++ [y i] ++
  gap (fun b => r b i) (π i) 2 ++ [x i] ++
  gap (fun b => r b i) (π i) 3 ++ [y i] ++
  gap (fun b => r b i) (π i) 4

def retained (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun j => j ≠ i ∧ j ≠ finRotate k i

def separator (i : Fin k) : List (Alphabet k B) :=
  (retained i).map y ++ (retained i).map x

def word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) :
    List (Alphabet k B) :=
  (List.finRange k).flatMap fun i => block r π i ++ separator i

theorem count_gap_left (rank : B → Fin 5) (π : List B) (j : Fin 5)
    (a : Fin k × Bool) : (gap rank π j).count (Sum.inl a) = 0 := by
  simp [gap, List.count_eq_zero]

theorem count_gap_right (rank : B → Fin 5) (π : List B) (j : Fin 5) (b : B) :
    (gap rank π j : List (Alphabet k B)).count (Sum.inr b) =
      if rank b = j then π.count b else 0 := by
  rw [gap, List.count_map_of_injective _ Sum.inr Sum.inr_injective]
  by_cases h : rank b = j
  · simp [h]
  · simp [h, List.count_eq_zero]

theorem count_block_left (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i).count (Sum.inl (j, side)) = if j = i then 2 else 0 := by
  simp only [block, List.count_append, count_gap_left]
  by_cases h : j = i
  · subst j
    cases side <;> simp [x, y]
  · cases side <;> simp [x, y, h, Ne.symm h]

theorem count_block_right (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (b : B) : (block r π i).count (Sum.inr b) = (π i).count b := by
  have hb : r b i = 0 ∨ r b i = 1 ∨ r b i = 2 ∨ r b i = 3 ∨ r b i = 4 := by
    have hv := (r b i).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hb with hb | hb | hb | hb | hb <;>
    simp [block, x, y, count_gap_right, hb]

theorem count_side_list (is : List (Fin k)) (a b : Bool) (j : Fin k) :
    (is.map (fun i => Sum.inl (i, a) : Fin k → Alphabet k B)).count (Sum.inl (j, b)) =
      if a = b then is.count j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases a <;> cases b <;> simp [ih, List.count_cons]

theorem count_retained (i j : Fin k) :
    (retained i).count j = if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  simp only [retained]
  split_ifs with h
  · rw [List.count_filter (by simpa only [decide_eq_true_eq] using h), List.count_finRange]
  · apply List.count_eq_zero.mpr
    simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using h

theorem count_separator_left (i j : Fin k) (side : Bool) :
    (separator i : List (Alphabet k B)).count (Sum.inl (j, side)) =
      if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  rw [separator, List.count_append]
  change ((retained i).map (fun j => Sum.inl (j, true) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) +
    ((retained i).map (fun j => Sum.inl (j, false) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) = _
  rw [count_side_list, count_side_list]
  cases side <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_add, add_zero, count_retained]

theorem count_separator_right (i : Fin k) (b : B) :
    (separator i : List (Alphabet k B)).count (Sum.inr b) = 0 := by
  simp [separator, x, y, List.count_eq_zero]

theorem rotate_ne (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split_ifs at hv with hi
    · simp [hi] at hv
      omega
    · omega

theorem count_block_separator_balance (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i ++ separator i).count (Sum.inl (j, side)) +
      (if j = finRotate k i then 1 else 0) = 1 + (if j = i then 1 else 0) := by
  have hi := rotate_ne hk i
  simp only [List.count_append, count_block_left, count_separator_left]
  by_cases hji : j = i <;> by_cases hjr : j = finRotate k i <;>
    simp_all

theorem count_word_eq_sum (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a : Alphabet k B) :
    (word r π).count a = ∑ i : Fin k, (block r π i ++ separator i).count a := by
  rw [word, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange k)]
  simp

/-- Each letter has exactly k occurrences in the displayed construction.
Uniformity already holds for k = 2; the representation proof requires k ≥ 3. -/
theorem word_uniform (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k))
    (π : Fin k → List B) (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) :
    Crown.Uniform k (word r π) := by
  intro a
  rw [count_word_eq_sum]
  cases a with
  | inr b =>
    have hc : ∀ i, (block r π i ++ separator i).count (Sum.inr b) = 1 := by
      intro i
      simp only [List.count_append, count_block_right, count_separator_right, Nat.add_zero]
      exact List.count_eq_one_of_mem (hπ i).1 ((hπ i).2 b)
    simp [hc]
  | inl a =>
    obtain ⟨j, side⟩ := a
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => count_block_separator_balance hk r π i j side)
    have hr : (∑ i : Fin k, if j = finRotate k i then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (finRotate k) (fun i => if j = i then (1 : ℕ) else 0)]
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr] at hs
    have hone : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    have hj : (∑ i : Fin k, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [hone, hj] at hs
    omega

theorem restrictPair_cons (d : B) (l : List B) (b c : B) :
    Crown.restrictPair (d :: l) b c =
      if d = b ∨ d = c then d :: Crown.restrictPair l b c else Crown.restrictPair l b c := by
  simp [Crown.restrictPair, List.filter_cons]

theorem restrictPair_of_not_mem_left (l : List B) (b c : B) (hb : b ∉ l) :
    Crown.restrictPair l b c = l.filter (fun x => x = c) := by
  apply List.filter_congr
  intro d hd
  have hdb : d ≠ b := fun he => hb (he ▸ hd)
  simp [hdb]

/-- Restriction of a permutation to two distinct letters remembers their relative order. -/
theorem restrictPair_permutation (l : List B) (hn : l.Nodup) (b c : B)
    (hb : b ∈ l) (hc : c ∈ l) (hbc : b ≠ c) :
    Crown.restrictPair l b c = if l.idxOf b < l.idxOf c then [b, c] else [c, b] := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hdb : d = b
    · subst d
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hbc)
      have ht : Crown.restrictPair l b c = [c] := by
        rw [restrictPair_of_not_mem_left l b c hn'.1, List.filter_eq,
          List.count_eq_one_of_mem hn'.2 hcl]
        rfl
      simp [restrictPair_cons, ht, hbc]
    by_cases hdc : d = c
    · subst d
      have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left hbc
      have ht : Crown.restrictPair l b c = [b] := by
        rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left l c b hn'.1,
          List.filter_eq, List.count_eq_one_of_mem hn'.2 hbl]
        rfl
      simp [restrictPair_cons, ht, hbc.symm]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hdb)
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
      have hh := ih hn'.2 hbl hcl
      simpa [restrictPair_cons, Orders.Before, List.idxOf_cons, hdb, hdc,
        Ne.symm hdb, Ne.symm hdc] using hh

def buckets (rank : B → Fin 5) (l : List B) : List B :=
  l.filter (fun b => rank b = 0) ++ l.filter (fun b => rank b = 1) ++
    l.filter (fun b => rank b = 2) ++ l.filter (fun b => rank b = 3) ++
      l.filter (fun b => rank b = 4)

omit [DecidableEq B] in
/-- Nondecreasing ranks make the five rank classes consecutive subwords. -/
theorem buckets_eq (rank : B → Fin 5) (l : List B)
    (hs : l.Pairwise (fun b c => rank b ≤ rank c)) : buckets rank l = l := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp hs
    have hz : ∀ j : Fin 5, j < rank d → l.filter (fun b => rank b = j) = [] := by
      intro j hj
      apply List.filter_eq_nil_iff.mpr
      intro b hb he
      have he' : rank b = j := of_decide_eq_true he
      have hh := hd b hb
      rw [he'] at hh
      exact (not_le_of_gt hj) hh
    have hi := ih hl
    have hr : rank d = 0 ∨ rank d = 1 ∨ rank d = 2 ∨ rank d = 3 ∨ rank d = 4 := by
      have hv := (rank d).isLt
      simp only [Fin.ext_iff]
      omega
    conv_rhs => rw [← hi]
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [buckets, hr, hz]

theorem pairwise_of_before (l : List B) (hn : l.Nodup) (rank : B → Fin 5)
    (hm : ∀ b c, Orders.Before l b c → rank b ≤ rank c) :
    l.Pairwise (fun b c => rank b ≤ rank c) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply hm
  simpa only [Orders.Before, hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij

def rightProjection (w : List (Alphabet k B)) : List B := w.filterMap Sum.getRight?

omit [DecidableEq B] in
theorem rightProjection_block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (hs : (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (block r π i) = π i := by
  simpa [rightProjection, block, gap, x, y, List.filterMap_map, List.filterMap_cons,
    Sum.getRight?, Function.comp_def,
    buckets] using buckets_eq (fun b => r b i) (π i) hs

omit [DecidableEq B] in
theorem rightProjection_separator (i : Fin k) :
    rightProjection (separator i : List (Alphabet k B)) = [] := by
  simp [rightProjection, separator, x, y, List.filterMap_map, Function.comp_def]

omit [DecidableEq B] in
theorem rightProjection_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (word r π) = (List.finRange k).flatMap π := by
  simp only [rightProjection, word, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro i _
  change rightProjection (block r π i ++ separator i) = π i
  simp only [rightProjection, List.filterMap_append]
  change rightProjection (block r π i) ++ rightProjection (separator i) = π i
  rw [rightProjection_block r π i (hs i), rightProjection_separator, List.append_nil]

theorem restrictPair_rightProjection (w : List (Alphabet k B)) (b c : B) :
    Crown.restrictPair w (Sum.inr b) (Sum.inr c) =
      (Crown.restrictPair (rightProjection w) b c).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a => simpa [Crown.restrictPair, rightProjection, List.filterMap_cons] using ih
    | inr a =>
      by_cases h : a = b ∨ a = c <;>
        simp [Crown.restrictPair, rightProjection, h] at ih ⊢ <;> exact ih

omit [DecidableEq B] in
theorem block_infix_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : block r π i <:+: word r π := by
  obtain ⟨as, bs, he⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  refine ⟨as.flatMap (fun j => block r π j ++ separator j),
    separator i ++ bs.flatMap (fun j => block r π j ++ separator j), ?_⟩
  simp [word, he, List.flatMap_append, List.append_assoc]

theorem restrict_gap_left_pair (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a b : Fin k × Bool) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inl b) = [] := by
  simp [Crown.restrictPair, gap, List.filter_map, Function.comp_def]

theorem different_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (s t : Bool) (hij : i ≠ j) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, s)) (Sum.inl (j, t)) := by
  have hr : Crown.restrictPair (block r π i) (Sum.inl (i, s)) (Sum.inl (j, t)) =
      [Sum.inl (i, s), Sum.inl (i, s)] := by
    simp only [block, Crown.restrictPair_append, restrict_gap_left_pair]
    cases s <;> cases t <;>
      simp [Crown.restrictPair, x, y, hij]
  apply Crown.not_alternates_of_repeat (x := Sum.inl (i, s))
  rw [← hr]
  exact List.IsInfix.filter _ (block_infix_word r π i)

def pairChunk (b c : B) (t : Bool) : List B := if t then [b, c] else [c, b]

omit [DecidableEq B] in
theorem pairChunk_front_eq (b c : B) (s t : Bool) (w : List B)
    (hc : (pairChunk b c s ++ pairChunk b c t ++ w).IsChain (· ≠ ·)) : s = t := by
  cases s <;> cases t <;> first | rfl | simp [pairChunk, List.isChain_cons_cons] at hc

omit [DecidableEq B] in
theorem pairChunks_same_head (b c : B) (t : Bool) (ts : List Bool)
    (hc : (pairChunk b c t ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·)) :
    ∀ u ∈ ts, u = t := by
  induction ts generalizing t with
  | nil => simp
  | cons s ts ih =>
    have he : t = s := pairChunk_front_eq b c t s (ts.flatMap (pairChunk b c))
      (by simpa only [List.flatMap_cons, List.append_assoc] using hc)
    have ht : (pairChunk b c s ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
      cases t <;> exact hc.tail.tail
    intro u hu
    rcases List.mem_cons.mp hu with hus | hu
    · exact hus.trans he.symm
    · exact (ih s ht u hu).trans he.symm

omit [DecidableEq B] in
theorem pairChunks_nonchain (b c : B) (ts : List Bool)
    (hf : false ∈ ts) (ht : true ∈ ts) :
    ¬ (ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
  intro hc
  cases ts with
  | nil => simp at hf
  | cons s ts =>
    have hh := pairChunks_same_head b c s ts hc
    cases s with
    | false => exact Bool.noConfusion (hh true (by simpa using ht))
    | true => exact Bool.noConfusion (hh false (by simpa using hf))

theorem permutations_nonedge (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates ((List.finRange k).flatMap π) b c := by
  let ts : List Bool := (List.finRange k).map fun i => decide ((π i).idxOf b < (π i).idxOf c)
  have hrestrict : Crown.restrictPair ((List.finRange k).flatMap π) b c =
      ts.flatMap (pairChunk b c) := by
    simp only [Crown.restrictPair, List.filter_flatMap, ts, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simpa only [Crown.restrictPair, pairChunk, decide_eq_true_eq] using
      restrictPair_permutation (π i) (hπ i).1 b c ((hπ i).2 b) ((hπ i).2 c) hbc
  have htrue : true ∈ ts := by
    obtain ⟨i, hi⟩ := hf
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  have hfalse : false ∈ ts := by
    obtain ⟨i, hi⟩ := hr
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_false (not_lt_of_gt hi)⟩
  unfold Crown.Alternates
  rw [hrestrict]
  exact pairChunks_nonchain b c ts hfalse htrue

theorem right_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates (word r π) (Sum.inr b) (Sum.inr c) := by
  have hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i) :=
    fun i => pairwise_of_before (π i) (hπ i).1 (fun b => r b i) (hm i)
  unfold Crown.Alternates
  rw [restrictPair_rightProjection, rightProjection_word r π hs, List.isChain_map]
  simpa only [Sum.inr.injEq, ne_eq, Crown.Alternates] using permutations_nonedge π hπ b c hbc hf hr

theorem restrict_block_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) : Crown.restrictPair (block r π j) (x i) (y i) =
      if j = i then [x i, y i, x i, y i] else [] := by
  simp only [block, x, y, Crown.restrictPair_append, restrict_gap_left_pair]
  by_cases h : j = i
  · subst j
    simp [Crown.restrictPair]
  · simp [Crown.restrictPair, h]

theorem restrict_side_list (js : List (Fin k)) (side : Bool) (i : Fin k) :
    Crown.restrictPair (js.map (fun j => Sum.inl (j, side) : Fin k → Alphabet k B))
      (x i) (y i) = List.replicate (js.count i) (Sum.inl (i, side)) := by
  cases side <;>
    simp [Crown.restrictPair, x, y, List.filter_map, Function.comp_def,
      List.filter_eq, List.map_replicate]

theorem restrict_separator_same_pair (i j : Fin k) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (x i) (y i) =
      if i ≠ j ∧ i ≠ finRotate k j then [y i, x i] else [] := by
  rw [separator, Crown.restrictPair_append]
  change Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, true))) (x i) (y i) ++
    Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, false))) (x i) (y i) = _
  rw [restrict_side_list, restrict_side_list, count_retained]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, x, y, -finRotate_apply]

def pairTokens (i j : Fin k) : List Bool :=
  (if j = i then [true, true] else []) ++
    if i ≠ j ∧ i ≠ finRotate k j then [false] else []

theorem restrict_word_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : Crown.restrictPair (word r π) (x i) (y i) =
      ((List.finRange k).flatMap (pairTokens i)).flatMap (pairChunk (x i : Alphabet k B) (y i)) := by
  simp only [word, Crown.restrictPair, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  change Crown.restrictPair (block r π j ++ separator j) (x i) (y i) = _
  rw [Crown.restrictPair_append, restrict_block_same_pair, restrict_separator_same_pair]
  by_cases hj : j = i <;> by_cases hi : i ≠ j ∧ i ≠ finRotate k j <;>
    simp [pairTokens, pairChunk, hj, hi, -finRotate_apply]

theorem coordinate_avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, ha, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem same_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    ¬ Crown.Alternates (word r π) (x i) (y i) := by
  have ht : true ∈ (List.finRange k).flatMap (pairTokens i) := by
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [pairTokens]⟩
  have hf : false ∈ (List.finRange k).flatMap (pairTokens i) := by
    obtain ⟨j, hji, hjr⟩ := coordinate_avoiding_two hk i ((finRotate k).symm i)
    have hir : i ≠ finRotate k j := by
      intro he
      apply hjr
      rw [he, Equiv.symm_apply_apply]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      by simp [pairTokens, hji, Ne.symm hji, hir, -finRotate_apply]⟩
  unfold Crown.Alternates
  rw [restrict_word_same_pair]
  exact pairChunks_nonchain (x i) (y i) _ hf ht

def RankAdjacent (q : Fin 5) (side : Bool) : Prop :=
  if side then q = 2 ∨ q = 3 else q = 1 ∨ q = 2

def beforeCount (q : Fin 5) (side : Bool) : ℕ :=
  (q.val + if side then 0 else 1) / 2

def crossLocal (q : Fin 5) (side : Bool) (a b : Alphabet k B) : List (Alphabet k B) :=
  List.replicate (beforeCount q side) a ++ [b] ++
    List.replicate (2 - beforeCount q side) a

theorem rank_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hq := q.isLt
  simp only [Fin.ext_iff]
  omega

omit [DecidableEq B] in
theorem crossLocal_edge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : RankAdjacent q side) : crossLocal q side a b = [a, b, a] := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount] at h ⊢

omit [DecidableEq B] in
theorem crossLocal_nonedge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : ¬ RankAdjacent q side) : ¬ (crossLocal q side a b).IsChain (· ≠ ·) := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount, List.isChain_cons_cons] at h ⊢

theorem restrict_gap_cross (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a : Fin k × Bool) (b : B) (hb : π.count b = 1) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inr b) =
      if rank b = q then [Sum.inr b] else [] := by
  rw [restrictPair_of_not_mem_left _ _ _ (by simp [gap]), List.filter_eq, count_gap_right]
  by_cases h : rank b = q <;> simp [h, hb]

theorem restrict_block_cross (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1) :
    Crown.restrictPair (block r π j) (Sum.inl (i, side)) (Sum.inr b) =
      if j = i then crossLocal (r b i) side (Sum.inl (i, side)) (Sum.inr b)
      else [Sum.inr b] := by
  simp only [block, Crown.restrictPair_append, restrict_gap_cross _ _ _ _ _ hb]
  by_cases hji : j = i
  · subst j
    rcases rank_cases (r b i) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, crossLocal, beforeCount]
  · rcases rank_cases (r b j) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, hji]

theorem restrict_separator_cross (i j : Fin k) (side : Bool) (b : B) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (Sum.inl (i, side)) (Sum.inr b) =
      if i ≠ j ∧ i ≠ finRotate k j then [Sum.inl (i, side)] else [] := by
  rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left _ _ _
    (by simp [separator, x, y]), List.filter_eq, count_separator_left]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, -finRotate_apply]

theorem cross_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : (π i).count b = 1)
    (hn : ¬ RankAdjacent (r b i) side) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  intro hc
  have hi := List.IsInfix.filter
    (fun a => decide (a = Sum.inl (i, side) ∨ a = Sum.inr b)) (block_infix_word r π i)
  have hlocal := crownChainSegment hc hi
  change (Crown.restrictPair (block r π i) (Sum.inl (i, side)) (Sum.inr b)).IsChain (· ≠ ·) at hlocal
  rw [restrict_block_cross r π i i side b hb, if_pos rfl] at hlocal
  exact crossLocal_nonedge (r b i) side (Sum.inl (i, side)) (Sum.inr b) hn hlocal

def edgeCell (a b : Alphabet k B) (i j : Fin k) : List (Alphabet k B) :=
  if j = i then [a, b, a] else if i = finRotate k j then [b] else [b, a]

omit [DecidableEq B] in
theorem edgeCell_nonempty (a b : Alphabet k B) (i j : Fin k) : edgeCell a b i j ≠ [] := by
  unfold edgeCell
  split_ifs <;> simp

omit [DecidableEq B] in
theorem edgeCell_chain (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    (edgeCell a b i j).IsChain (· ≠ ·) := by
  unfold edgeCell
  split_ifs <;> simp [List.isChain_cons_cons, hab, Ne.symm hab]

omit [DecidableEq B] in
theorem edgeCell_boundary (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    ∀ u ∈ (edgeCell a b i j).getLast?, ∀ v ∈ (edgeCell a b i (finRotate k j)).head?, u ≠ v := by
  by_cases hji : j = i
  · subst j
    have hi := rotate_ne hk i
    simp only [edgeCell, if_neg hi]
    split_ifs <;> simp [hab]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := Ne.symm (rotate_ne hk j)
      simp [edgeCell, hir, hjr, Ne.symm hab, -finRotate_apply]
    · simp only [edgeCell, if_neg hji, if_neg hir, if_neg (Ne.symm hir)]
      split_ifs <;> simp [hab]

theorem finRange_successor_chain (k : ℕ) :
    (List.finRange k).IsChain (fun i j => j = finRotate k i) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  simp only [List.length_finRange] at hn
  simp only [List.getElem_finRange]
  cases k with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega : n < m)).symm

omit [DecidableEq B] in
theorem edgeCells_chain (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i : Fin k) :
    ((List.finRange k).flatMap (edgeCell a b i)).IsChain (· ≠ ·) := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).mpr
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact edgeCell_chain a b hab i j
    · rw [List.isChain_map]
      apply (finRange_successor_chain k).imp
      intro j l he
      subst l
      exact edgeCell_boundary hk a b hab i j
  · intro he
    obtain ⟨j, _, hj⟩ := List.mem_map.mp he
    exact edgeCell_nonempty a b i j hj

theorem restrict_cell_edge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.restrictPair (block r π j ++ separator j) (Sum.inl (i, side)) (Sum.inr b) =
      edgeCell (Sum.inl (i, side)) (Sum.inr b) i j := by
  rw [Crown.restrictPair_append, restrict_block_cross r π i j side b hb,
    restrict_separator_cross]
  by_cases hji : j = i
  · subst j
    simp [edgeCell, crossLocal_edge _ _ _ _ he]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := fun hh => hji (hh.trans hir.symm)
      simp [edgeCell, hir, hjr, -finRotate_apply]
    · simp [edgeCell, hji, Ne.symm hji, hir, -finRotate_apply]

theorem cross_edge (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  have hw : Crown.restrictPair (word r π) (Sum.inl (i, side)) (Sum.inr b) =
      (List.finRange k).flatMap (edgeCell (Sum.inl (i, side)) (Sum.inr b) i) := by
    simp only [word, Crown.restrictPair, List.filter_flatMap]
    apply List.flatMap_congr
    intro j _
    exact restrict_cell_edge r π i j side b (hb j) he
  unfold Crown.Alternates
  rw [hw]
  exact edgeCells_chain hk _ _ (by simp) i

theorem cross_iff (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) ↔ RankAdjacent (r b i) side := by
  constructor
  · intro ha
    exact Classical.byContradiction (fun hn => cross_nonedge r π i side b (hb i) hn ha)
  · exact cross_edge hk r π i side b hb

theorem left_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a b : Fin k × Bool) (hab : a ≠ b) :
    ¬ Crown.Alternates (word r π) (Sum.inl a) (Sum.inl b) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hab rfl)
    · exact same_pair_nonedge hk r π i
    · rw [Crown.alternates_comm]
      exact same_pair_nonedge hk r π i
    · exact False.elim (hab rfl)
  · exact different_pair_nonedge r π i j s t hij

def rankGraph (r : B → Ranks.CompletedRow (Fin k)) : SimpleGraph (Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => RankAdjacent (r b p.1) p.2
    | Sum.inr b, Sum.inl p => RankAdjacent (r b p.1) p.2
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- L06--L07: the explicit construction represents the graph prescribed by
the completed ranks, and has exactly k occurrences of every vertex. -/
theorem word_represents_rankGraph (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (ho : ∀ b c, b ≠ c → (∃ i, Orders.Before (π i) b c) ∧
      (∃ i, Orders.Before (π i) c b)) :
    Crown.Represents (rankGraph r) k (word r π) := by
  have hk2 : 2 ≤ k := by omega
  have hc : ∀ b j, (π j).count b = 1 :=
    fun b j => List.count_eq_one_of_mem (hπ j).1 ((hπ j).2 b)
  refine ⟨by omega, word_uniform hk2 r π hπ, ?_⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hn := left_pair_nonedge hk r π a b (fun he => hab (congrArg Sum.inl he))
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩
    | inr b => exact (cross_iff hk2 r π a.1 a.2 b (hc b)).symm
  | inr a =>
    cases b with
    | inl b =>
      rw [Crown.alternates_comm]
      exact (cross_iff hk2 r π b.1 b.2 a (hc a)).symm
    | inr b =>
      have hab' : a ≠ b := fun he => hab (congrArg Sum.inr he)
      have hn := right_pair_nonedge r π hπ hm a b hab' (ho a b hab').1 (ho a b hab').2
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩

/-- The graph of an initial rank table. Choosing zero for stars specifies
its adjacency only; it makes no assertion that this completion is feasible. -/
def initialRankGraph (rows : B → Ranks.InitialRow (Fin k)) : SimpleGraph (Alphabet k B) :=
  rankGraph (fun b => Ranks.complete (rows b) false)

theorem completion_preserves_adjacency (ρ : Ranks.InitialRow (Fin k))
    (r : Ranks.CompletedRow (Fin k)) (hr : Ranks.Completes ρ r) (i : Fin k) (side : Bool) :
    RankAdjacent (r i) side ↔ RankAdjacent (Ranks.complete ρ false i) side := by
  cases hi : ρ i with
  | none =>
    have he : r i = 0 ∨ r i = 4 := by simpa [hi] using hr i
    rcases he with he | he <;> cases side <;>
      simp [RankAdjacent, Ranks.complete, Ranks.completeEntry, hi, he]
  | some u =>
    have he : r i = Ranks.prescribed u := by simpa [hi] using hr i
    simp [Ranks.complete, Ranks.completeEntry, hi, he]

theorem completion_graph_eq (rows : B → Ranks.InitialRow (Fin k))
    (r : B → Ranks.CompletedRow (Fin k)) (hr : ∀ b, Ranks.Completes (rows b) (r b)) :
    rankGraph r = initialRankGraph rows := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact completion_preserves_adjacency (rows b) (r b) (hr b) a.1 a.2
  | inr a =>
    cases b with
    | inl b => exact completion_preserves_adjacency (rows a) (r a) (hr a) b.1 b.2
    | inr b => rfl

/-- A feasible oriented rank table gives a genuine k-uniform graph representation.
The vertex type contains every paired endpoint and every row label, including
distinct labels with identical rows. -/
theorem feasible_representable [Fintype B] (hk : 3 ≤ k)
    (rows : B → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    Crown.KRepresentable (initialRankGraph rows) k := by
  obtain ⟨r, π, hr, hπ, hm, ho⟩ := Orders.feasible_coordinate_orders (by omega : 2 ≤ k) rows hf
  rw [← completion_graph_eq rows r hr]
  exact ⟨word r π, word_represents_rankGraph hk r π hπ hm ho⟩


end Crown.Blocks

/- Source module Crown.Arithmetic (tail and ceiling bounds) -/
namespace Crown.Arithmetic

theorem orientation_tail (k : ℕ) (hk : 8 ≤ k) : k * (2 * k - 1) < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) * (2 * (k + 1) - 1) < 2 * (k * (2 * k - 1)) := by
      have hsub : 2 * k - 1 + 1 = 2 * k := by omega
      have hsub' : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub']
      have hmul : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk
      have hprod := congrArg (fun t : ℕ => k * t) hsub
      nlinarith
    have he : k + 1 - 1 = k - 1 + 1 := by omega
    rw [he, pow_succ]
    omega

theorem choose_even_two (k : ℕ) : Nat.choose (2 * k) 2 = k * (2 * k - 1) := by
  rw [Nat.choose_two_right]
  have heq : 2 * k * (2 * k - 1) = k * (2 * k - 1) * 2 := by ac_rfl
  rw [heq]
  omega

theorem orientation_count_lt (k : ℕ) (hk : 8 ≤ k) :
    2 * Nat.choose (2 * k) 2 < 2 ^ k := by
  rw [choose_even_two]
  have ht := orientation_tail k hk
  have he : k - 1 + 1 = k := by omega
  have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, he]
  rw [hp]
  omega

theorem small_parts_bound (m n : ℕ) (hN : 9 ≤ m + n) : 3 ≤ (m + n + 3) / 4 := by omega

theorem even_unbalanced_bound (k n : ℕ) (hn : 2 * k < n) :
    k + 1 ≤ (2 * k + n + 3) / 4 := by omega

theorem odd_unbalanced_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    k + 1 ≤ (2 * k - 1 + n + 3) / 4 := by omega

theorem odd_near_balanced_bound (k n : ℕ) (hk : 1 ≤ k)
    (hlo : 2 * k - 1 ≤ n) (hhi : n ≤ 2 * k + 1) :
    (2 * k - 1 + n + 3) / 4 = k := by omega

end Crown.Arithmetic

/- Source module Crown.Counting -/
namespace Crown.Counting
open scoped BigOperators

abbrev Orientations (k : ℕ) := Fin k → Bool

/-- The exact finite union bound. The bad sets need not be disjoint. -/
theorem exists_avoiding_of_sum_card_lt {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω)
    (hsmall : (∑ i ∈ indices, (bad i).card) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  have hunion : (indices.biUnion bad).card < samples.card :=
    Finset.card_biUnion_le.trans_lt hsmall
  obtain ⟨ω, hω, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨ω, hω, ?_⟩
  intro i hi hbad
  exact hgood (Finset.mem_biUnion.mpr ⟨i, hi, hbad⟩)

/-- A finite union bound with a separately proved bound for each event. -/
theorem exists_avoiding_of_bounds {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ι → ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound i)
    (hsmall : (∑ i ∈ indices, bound i) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_sum_card_lt
  exact (Finset.sum_le_sum hbound).trans_lt hsmall

/-- The equal-event-bound form used for independently oriented pairs. -/
theorem exists_avoiding_of_uniform_bound {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound)
    (hsmall : indices.card * bound < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_bounds indices samples bad (fun _ => bound) hbound
  simpa using hsmall

/-- The pair/triple form of the union bound, with potentially different
index types and overlapping bad events. -/
theorem exists_avoiding_two_families {ι κ Ω : Type*} [DecidableEq Ω]
    (left : Finset ι) (right : Finset κ) (samples : Finset Ω)
    (badLeft : ι → Finset Ω) (badRight : κ → Finset Ω)
    (hsmall : (∑ i ∈ left, (badLeft i).card) +
      (∑ j ∈ right, (badRight j).card) < samples.card) :
    ∃ ω ∈ samples,
      (∀ i ∈ left, ω ∉ badLeft i) ∧ (∀ j ∈ right, ω ∉ badRight j) := by
  have hcard : (left.biUnion badLeft ∪ right.biUnion badRight).card < samples.card :=
    calc
      _ ≤ (left.biUnion badLeft).card + (right.biUnion badRight).card := Finset.card_union_le ..
      _ ≤ (∑ i ∈ left, (badLeft i).card) + (∑ j ∈ right, (badRight j).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ < samples.card := hsmall
  obtain ⟨ω, hω, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨ω, hω, ?_, ?_⟩
  · intro i hi hbad
    exact hgood (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hbad⟩))
  · intro j hj hbad
    exact hgood (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hbad⟩))

theorem card_orientations (k : ℕ) : Fintype.card (Orientations k) = 2 ^ k := by
  simp [Orientations]

theorem card_vertex_pairs (k : ℕ) :
    ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2).card = Nat.choose (2 * k) 2 := by
  simp

/-- P03 as an existence argument once the P01/P02 per-pair bounds have
been established. Its hypotheses explicitly retain those semantic duties. -/
theorem exists_good_orientation (k : ℕ) (hk : 8 ≤ k)
    (bad : Finset (Fin (2 * k)) → Finset (Orientations k))
    (hbound : ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2,
      (bad pair).card ≤ 2) :
    ∃ ω : Orientations k,
      ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2, ω ∉ bad pair := by
  have hsmall : ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2).card * 2 <
      (Finset.univ : Finset (Orientations k)).card := by
    rw [card_vertex_pairs, Finset.card_univ, card_orientations]
    simpa [Nat.mul_comm] using Arithmetic.orientation_count_lt k hk
  obtain ⟨ω, _, hgood⟩ := exists_avoiding_of_uniform_bound
    ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2)
    (Finset.univ : Finset (Orientations k)) bad 2 hbound hsmall
  exact ⟨ω, hgood⟩

end Crown.Counting

/- Source module Crown.Orientations -/
/-!
# Independently orienting a fixed pairing

An input row gives the two adjacency bits at each pair. An orientation either
retains or exchanges the endpoints. This module establishes the at-most-two
bad-orientation bound of P01/P02 directly from these neighbourhood bits.
The values `some 0`, `some 1`, `some 2` use the rank encoding of `Crown.Ranks`
and therefore represent the manuscript's prescribed ranks 1, 2, 3.
-/

namespace Crown.Orientations

open Crown.Ranks

abbrev NeighbourRow (I : Type*) := I → Bool × Bool

def entry : Bool × Bool → Bool → Option (Fin 3)
  | (false, false), _ => none
  | (true, true), _ => some 1
  | (true, false), o => if o then some 2 else some 0
  | (false, true), o => if o then some 0 else some 2

def row {I : Type*} (N : NeighbourRow I) (o : I → Bool) : InitialRow I :=
  fun i => entry (N i) (o i)

def zeroRow {I : Type*} (N : NeighbourRow I) (o : I → Bool) : CompletedRow I :=
  complete (row N o) false

def DoubleStar {I : Type*} (N : NeighbourRow I) : Prop :=
  ∃ i j, i ≠ j ∧ N i = (false, false) ∧ N j = (false, false)

/-- Multi-star rows are completed with both extremes, so only the other
rows contribute bad events. The remaining stars receive zero. -/
def PairBad {I : Type*} (N M : NeighbourRow I) (o : I → Bool) : Prop :=
  ¬ DoubleStar N ∧ ¬ DoubleStar M ∧
    (StrictBelow (zeroRow N o) (zeroRow M o) ∨ StrictBelow (zeroRow M o) (zeroRow N o))

noncomputable def badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (PairBad N M)

noncomputable def directedBad {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (fun o => StrictBelow (zeroRow N o) (zeroRow M o))

theorem entry_none_iff : ∀ p : Bool × Bool, ∀ o : Bool,
    entry p o = none ↔ p = (false, false) := by decide

/-- A strict comparison of two prescribed ranks can hold for at most one
of the two orientations of the same pair. -/
theorem prescribed_comparison_orientation_unique :
    ∀ p q : Bool × Bool, ∀ a b : Bool,
      p ≠ (false, false) → q ≠ (false, false) →
      completeEntry (entry p a) false < completeEntry (entry q a) false →
      completeEntry (entry p b) false < completeEntry (entry q b) false → a = b := by decide

theorem doubleStar_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    DoubleStar N ↔ MultiStar (row N o) := by
  simp only [DoubleStar, MultiStar, row, entry_none_iff]

theorem fixed_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    Fixed (row N o) ↔ ∀ i, N i ≠ (false, false) := by
  constructor
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mpr hi)
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mp hi)

theorem pairBad_swap {I : Type*} (N M : NeighbourRow I) (o : I → Bool) :
    PairBad N M o ↔ PairBad M N o := by
  constructor <;> rintro ⟨hN, hM, h⟩ <;> exact ⟨hM, hN, h.symm⟩

theorem mem_badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) (o : Counting.Orientations k) :
    o ∈ badOrientations N M ↔ PairBad N M o := by
  classical
  simp [badOrientations]

theorem strict_zero_upper_fixed {I : Type*} (N M : NeighbourRow I) (o : I → Bool)
    (h : StrictBelow (zeroRow N o) (zeroRow M o)) : ∀ i, M i ≠ (false, false) := by
  intro i hi
  have hz : zeroRow M o i = 0 := by
    simp [zeroRow, complete, row, entry, hi, completeEntry]
  have hlt := h i
  rw [hz] at hlt
  exact Nat.not_lt_zero _ hlt

theorem bad_card_le_two_of_star {k : ℕ} (N M : NeighbourRow (Fin k))
    (j : Fin k) (hj : N j = (false, false)) : (badOrientations N M).card ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun o : Counting.Orientations k => o j) (badOrientations N M) := by
    intro a ha b hb hab
    have ha' := (mem_badOrientations N M a).mp ha
    have hb' := (mem_badOrientations N M b).mp hb
    have hforwardA : StrictBelow (zeroRow N a) (zeroRow M a) :=
      ha'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N a h j hj)
    have hforwardB : StrictBelow (zeroRow N b) (zeroRow M b) :=
      hb'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N b h j hj)
    funext i
    by_cases hij : i = j
    · simpa [hij] using hab
    · have hNi : N i ≠ (false, false) := fun hi => ha'.1 ⟨i, j, hij, hi, hj⟩
      exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
        hNi (strict_zero_upper_fixed N M a hforwardA i) (hforwardA i) (hforwardB i)
  have hcard := Finset.card_le_card_of_injOn (fun o : Counting.Orientations k => o j)
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

theorem directed_bad_card_le_one {k : ℕ} (N M : NeighbourRow (Fin k))
    (hN : ∀ i, N i ≠ (false, false)) (hM : ∀ i, M i ≠ (false, false)) :
    (directedBad N M).card ≤ 1 := by
  classical
  unfold directedBad
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  funext i
  exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
    (hN i) (hM i) (ha' i) (hb' i)

/-- P01/P02: every unordered pair of rows excludes at most two orientations,
with no restriction on repeated or empty neighbourhoods. -/
theorem bad_card_le_two {k : ℕ} (N M : NeighbourRow (Fin k)) :
    (badOrientations N M).card ≤ 2 := by
  classical
  by_cases hN : ∃ j, N j = (false, false)
  · obtain ⟨j, hj⟩ := hN
    exact bad_card_le_two_of_star N M j hj
  by_cases hM : ∃ j, M j = (false, false)
  · obtain ⟨j, hj⟩ := hM
    have heq : badOrientations N M = badOrientations M N := by
      ext o
      simp only [mem_badOrientations, pairBad_swap N M o]
    rw [heq]
    exact bad_card_le_two_of_star M N j hj
  have hN' : ∀ i, N i ≠ (false, false) := by simpa using hN
  have hM' : ∀ i, M i ≠ (false, false) := by simpa using hM
  let left := directedBad N M
  let right := directedBad M N
  have hsub : badOrientations N M ⊆ left ∪ right := by
    intro o ho
    have h := ((mem_badOrientations N M o).mp ho).2.2
    simpa [left, right, directedBad] using h
  have hleft : left.card ≤ 1 := directed_bad_card_le_one N M hN' hM'
  have hright : right.card ≤ 1 := directed_bad_card_le_one M N hM' hN'
  calc
    _ ≤ (left ∪ right).card := Finset.card_le_card hsub
    _ ≤ left.card + right.card := Finset.card_union_le ..
    _ ≤ 2 := by omega

theorem not_doubleStar_of_fixed {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : Fixed (row N o)) : ¬ DoubleStar N := by
  intro hd
  obtain ⟨i, j, hij, hi, hj⟩ := (doubleStar_iff N o).mp hd
  exact h i hi

theorem not_doubleStar_of_oneStar {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : OneStar (row N o)) : ¬ DoubleStar N := by
  obtain ⟨j, hj, huniq⟩ := h
  intro hd
  obtain ⟨a, b, hab, ha, hb⟩ := (doubleStar_iff N o).mp hd
  exact hab ((huniq a ha).trans (huniq b hb).symm)

/-- Excluding the bad events really gives the manuscript's feasibility
predicate. Multi-star rows are restored by the already proved rank lemma. -/
theorem feasible_of_no_pairBad {I V : Type*} [Nonempty I]
    (N : V → NeighbourRow I) (o : I → Bool)
    (hgood : ∀ b c, b ≠ c → ¬ PairBad (N b) (N c) o) :
    Feasible (fun b => row (N b) o) := by
  classical
  have hnone : ∀ b, ¬ DirectOne (fun b => row (N b) o) b := by
    rintro b ⟨hb, c, hc, hpot⟩
    have hbc : b ≠ c := by
      intro heq
      subst c
      exact fixed_not_hasStar hc (oneStar_hasStar hb)
    apply hgood b c hbc
    refine ⟨not_doubleStar_of_oneStar (N b) o hb,
      not_doubleStar_of_fixed (N c) o hc, Or.inl ?_⟩
    exact (strictBelow_complete_iff (row (N b) o) (row (N c) o) false false).mpr
      ⟨hpot, fun _ => rfl, fun hs => False.elim (fixed_not_hasStar hc hs)⟩
  apply (feasible_iff_constraints _).mpr
  constructor
  · intro b c hb hc hpot
    have hs := (fixed_fixed_comparison hb hc false false).mpr hpot
    by_cases hbc : b = c
    · subst c
      exact Nat.lt_irrefl _ (hs (Classical.arbitrary I))
    · exact hgood b c hbc ⟨not_doubleStar_of_fixed (N b) o hb,
        not_doubleStar_of_fixed (N c) o hc, Or.inl hs⟩
  · refine ⟨fun _ => false, ?_, ?_, ?_⟩
    · intro b hb
      exact False.elim (hnone b hb)
    · intro b hb
      rfl
    · intro b c hedge hb
      exact hb

noncomputable def badPairFamily {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (pair : Finset (Fin (2 * k))) : Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (fun o =>
    ∃ b ∈ pair, ∃ c ∈ pair, b ≠ c ∧ PairBad (N b) (N c) o)

theorem badPairFamily_pair {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (b c : Fin (2 * k)) (hbc : b ≠ c) :
    badPairFamily N {b, c} = badOrientations (N b) (N c) := by
  classical
  ext o
  simp only [badPairFamily, Finset.mem_filter, Finset.mem_univ, true_and, mem_badOrientations]
  constructor
  · rintro ⟨u, hu, v, hv, huv, hbad⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hbad
    · exact (pairBad_swap _ _ _).mp hbad
    · exact False.elim (huv rfl)
  · intro hbad
    exact ⟨b, by simp, c, by simp, hbc, hbad⟩

/-- P01--P03: every set of 2k neighbourhood rows on a fixed k-pair
partition has a feasible orientation when k≥8. All row values are allowed,
including duplicate, empty and complete neighbourhoods. -/
theorem exists_feasible_orientation (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → NeighbourRow (Fin k)) :
    ∃ o : Counting.Orientations k, Feasible (fun b => row (N b) o) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hbound : ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2,
      (badPairFamily N pair).card ≤ 2 := by
    intro pair hp
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [badPairFamily_pair N b c hbc]
    exact bad_card_le_two (N b) (N c)
  obtain ⟨o, ho⟩ := Counting.exists_good_orientation k hk (badPairFamily N) hbound
  refine ⟨o, feasible_of_no_pairBad N o ?_⟩
  intro b c hbc hbad
  have hp : ({b, c} : Finset (Fin (2 * k))) ∈
      (Finset.univ : Finset (Fin (2 * k))).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, by simp [hbc]⟩
  apply ho {b, c} hp
  rw [badPairFamily_pair N b c hbc]
  exact (mem_badOrientations (N b) (N c) o).mpr hbad


end Crown.Orientations

/- Source module Crown.BalancedLarge -/
/-!
# Balanced bipartite graphs with at least sixteen vertices in each part

The raw adjacency bits remain unrestricted. The orientation supplied by
`Crown.Orientations` exchanges the two endpoints of selected pairs; the
explicit equivalence below transports the constructed word back to the
original graph. Thus no feasibility assumption occurs in the conclusion.
-/

namespace Crown.BalancedLarge

variable {k : ℕ} {B : Type*}

def bit (p : Bool × Bool) (side : Bool) : Bool := if side then p.2 else p.1

def rawGraph (N : B → Orientations.NeighbourRow (Fin k)) :
    SimpleGraph (Blocks.Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => bit (N b p.1) p.2 = true
    | Sum.inr b, Sum.inl p => bit (N b p.1) p.2 = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def endpointSwap (o : Fin k → Bool) : (Fin k × Bool) ≃ (Fin k × Bool) where
  toFun p := (p.1, xor p.2 (o p.1))
  invFun p := (p.1, xor p.2 (o p.1))
  left_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]
  right_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]

def alphabetSwap (o : Fin k → Bool) : Blocks.Alphabet k B ≃ Blocks.Alphabet k B :=
  Equiv.sumCongr (endpointSwap o) (Equiv.refl B)

theorem entry_adjacent : ∀ p : Bool × Bool, ∀ o s : Bool,
    Blocks.RankAdjacent (Ranks.completeEntry (Orientations.entry p o) false) s ↔
      bit p (xor s o) = true := by
  rintro ⟨a, b⟩ o s
  cases a <;> cases b <;> cases o <;> cases s <;>
    simp [Blocks.RankAdjacent, Ranks.completeEntry, Ranks.prescribed, Orientations.entry, bit]

theorem swap_adj (N : B → Orientations.NeighbourRow (Fin k)) (o : Fin k → Bool)
    (a b : Blocks.Alphabet k B) :
    (rawGraph N).Adj (alphabetSwap o a) (alphabetSwap o b) ↔
      (Blocks.initialRankGraph (fun b => Orientations.row (N b) o)).Adj a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact (entry_adjacent (N b a.1) (o a.1) a.2).symm
  | inr a =>
    cases b with
    | inl b => exact (entry_adjacent (N a b.1) (o b.1) b.2).symm
    | inr b => rfl

/-- P03 followed by the full block construction: every unrestricted
2k-row adjacency table has a k-uniform representative for k≥8. -/
theorem raw_representable (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (rawGraph N) k := by
  obtain ⟨o, ho⟩ := Orientations.exists_feasible_orientation k hk N
  obtain ⟨w, hw⟩ := Blocks.feasible_representable (by omega : 3 ≤ k)
    (fun b => Orientations.row (N b) o) ho
  exact ⟨w.map (alphabetSwap o), Crown.represents_equiv (alphabetSwap o) (swap_adj N o) hw⟩

/-- A bipartite graph with arbitrary Boolean adjacency matrix. -/
def matrixGraph {A B : Type*} (M : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj a b := match a, b with
    | Sum.inl a, Sum.inr b => M a b = true
    | Sum.inr b, Sum.inl a => M a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

noncomputable def pairEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2 * k) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

/-- Every bipartite graph with two labelled parts of size 2k is
k-representable when k≥8. No condition is imposed on its adjacency matrix. -/
theorem matrix_representable (k : ℕ) (hk : 8 ≤ k)
    (M : Fin (2 * k) → Fin (2 * k) → Bool) :
    Crown.KRepresentable (matrixGraph M) k := by
  let N : Fin (2 * k) → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (pairEquiv k (i, false)) b, M (pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (pairEquiv k) (Equiv.refl (Fin (2 * k)))
  obtain ⟨w, hw⟩ := raw_representable k hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.BalancedLarge

/- Source module Crown.Baseline -/
namespace Crown.Baseline

variable {k : ℕ} {B : Type*}

def reverseRank (r : Fin 5) : Fin 5 := ⟨4 - r.val, by omega⟩

def extendedRanks (z : Fin k) (r : B → Ranks.CompletedRow (Fin k)) :
    B → Ranks.CompletedRow (Fin (k + 1)) :=
  fun b => Fin.lastCases (reverseRank (r b z)) (r b)

theorem extendedRanks_incomparable (z : Fin k) (r : B → Ranks.CompletedRow (Fin k))
    (b c : B) : ¬ Ranks.StrictBelow (extendedRanks z r b) (extendedRanks z r c) := by
  intro h
  have hfirst := h z.castSucc
  have hlast := h (Fin.last k)
  simp only [extendedRanks, Fin.lastCases_castSucc, Fin.lastCases_last] at hfirst hlast
  change (r b z).val < (r c z).val at hfirst
  change 4 - (r b z).val < 4 - (r c z).val at hlast
  have hb := (r b z).isLt
  have hc := (r c z).isLt
  omega

def alphabetEmbedding : Blocks.Alphabet k B ↪ Blocks.Alphabet (k + 1) B where
  toFun := Sum.map (fun p => (p.1.castSucc, p.2)) id
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        have hi := Fin.castSucc_injective k h.1
        exact congrArg Sum.inl (Prod.ext hi h.2)
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (Sum.inr.inj h)

/-- R01 for any completed rank table, with no comparability restriction. -/
theorem rankGraph_representable [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) :
    Crown.KRepresentable (Blocks.rankGraph r) (k + 1) := by
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨π, hπ, hm, ho⟩ := Orders.coordinate_orders (by omega : 2 ≤ k + 1)
    (extendedRanks z r) (fun b c _ => extendedRanks_incomparable z r b c)
  have hrep : Crown.KRepresentable (Blocks.rankGraph (extendedRanks z r)) (k + 1) :=
    ⟨_, Blocks.word_represents_rankGraph (by omega) _ π hπ hm ho⟩
  apply Crown.kRepresentable_of_inducedEmbedding alphabetEmbedding _ hrep
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change Blocks.RankAdjacent (r b a.1) a.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (reverseRank (r b z)) (r b) a.1.castSucc) a.2
      rw [Fin.lastCases_castSucc]
  | inr a =>
    cases b with
    | inl b =>
      change Blocks.RankAdjacent (r a b.1) b.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (reverseRank (r a z)) (r a) b.1.castSucc) b.2
      rw [Fin.lastCases_castSucc]
    | inr b => rfl

theorem raw_representable [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (N : B → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (BalancedLarge.rawGraph N) (k + 1) := by
  let rows := fun b => Orientations.row (N b) (fun _ => false)
  obtain ⟨w, hw⟩ := rankGraph_representable hk (fun b => Ranks.complete (rows b) false)
  exact ⟨w.map (BalancedLarge.alphabetSwap (fun _ => false)),
    Crown.represents_equiv (BalancedLarge.alphabetSwap (fun _ => false))
      (BalancedLarge.swap_adj N (fun _ => false)) hw⟩

/-- Every bipartite graph with one part of size 2k and an arbitrary finite
other part is (k+1)-representable for k≥2. -/
theorem matrix_representable [Fintype B] [DecidableEq B] (k : ℕ) (hk : 2 ≤ k)
    (M : Fin (2 * k) → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) (k + 1) := by
  let N : B → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (BalancedLarge.pairEquiv k (i, false)) b,
      M (BalancedLarge.pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (BalancedLarge.pairEquiv k) (Equiv.refl B)
  obtain ⟨w, hw⟩ := raw_representable hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.Baseline

/- Source module Crown.SpecialRows -/
/-! With one distinguished coordinate restricted to star or rank one, the
short-obstruction classification also holds for three coordinates. -/

namespace Crown.SpecialRows
open Crown.Ranks

universe u
variable {k : Nat} {V : Type u} (rows : V → InitialRow (Fin k)) (z : Fin k)

theorem comparison_star (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    {a b : V} (h : PotentialBelow (rows a) (rows b)) :
    rows a z = none ∨ rows b z = none := by
  rcases hsp a with ha | ha
  · exact Or.inl ha
  rcases hsp b with hb | hb
  · exact Or.inr hb
  exact False.elim ((Nat.lt_irrefl 0) (h z 0 0 ha hb))

theorem avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases hi : i = a
    · exact Or.inl hi
    · exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, hi, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem no_three_star_fixed (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) (a b c u : V)
    (ha : OneStar (rows a)) (hb : OneStar (rows b)) (hc : OneStar (rows c))
    (hu : Fixed (rows u)) (hab : PotentialBelow (rows a) (rows b))
    (hbc : PotentialBelow (rows b) (rows c)) (hcu : PotentialBelow (rows c) (rows u)) : False := by
  have hcz : rows c z = none := (comparison_star rows z hsp hcu).resolve_right (hu z)
  obtain ⟨ic, hic, huc⟩ := hc
  have hicz : ic = z := (huc z hcz).symm
  subst ic
  obtain ⟨ia, hia, hua⟩ := ha
  obtain ⟨ib, hib, hub⟩ := hb
  rcases comparison_star rows z hsp hab with haz | hbz
  · have hiaz : ia = z := (hua z haz).symm
    subst ia
    obtain ⟨i, hiz, hib'⟩ := avoiding_two hk z ib
    exact no_four_nonstar (rows a) (rows b) (rows c) (rows u) i
      (fun h => hiz (hua i h)) (fun h => hib' (hub i h))
      (fun h => hiz (huc i h)) (hu i) hab hbc hcu
  · have hibz : ib = z := (hub z hbz).symm
    subst ib
    obtain ⟨i, hiz, hia'⟩ := avoiding_two hk z ia
    exact no_four_nonstar (rows a) (rows b) (rows c) (rows u) i
      (fun h => hia' (hua i h)) (fun h => hiz (hub i h))
      (fun h => hiz (huc i h)) (hu i) hab hbc hcu

theorem no_fixed_two_star_fixed (hk : 3 ≤ k) (a b c d : InitialRow (Fin k))
    (ha : Fixed a) (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c) (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic⟩ := avoiding_two hk ib ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem forced_short (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) {b : V}
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨ (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
      PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed rows z hsp hk y x c u
        he.2.1 he.1 hc hu he.2.2 hxc hcu)

theorem forced_zero_iff_direct (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short rows z hsp hk hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed hk (rows l) (rows b) (rows c) (rows u)
        hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem feasible_iff (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) :
    Feasible rows ↔ NoFixedPair rows ∧ ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, choice_exists_iff, forced_zero_iff_direct rows z hsp hk]


end Crown.SpecialRows

/- Source module Crown.OddRanks -/
namespace Crown.OddRanks
open scoped BigOperators

open Crown.Ranks

variable {k : ℕ} {B : Type*}

def degree (N : Orientations.NeighbourRow (Fin k)) : ℕ :=
  ∑ i, ((if (N i).1 then 1 else 0) + (if (N i).2 then 1 else 0))

def Centre (N : Orientations.NeighbourRow (Fin k)) (z : Fin k) : Prop :=
  ∀ i, N i = if i = z then (false, false) else (true, true)

def Safe (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k) : Prop :=
  (¬ ∃ c, Centre (N c) z) ∨
    ∀ l u, degree (N l) = k → degree (N u) = k →
      (N l z).1 = true → (N u z).1 = true → l = u

abbrev rows (N : B → Orientations.NeighbourRow (Fin k)) : B → InitialRow (Fin k) :=
  fun b => Orientations.row (N b) (fun _ => false)

theorem entry_zero_iff (p : Bool × Bool) :
    Orientations.entry p false = some 0 ↔ p = (true, false) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem entry_one_iff (p : Bool × Bool) :
    Orientations.entry p false = some 1 ↔ p = (true, true) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem entry_two_iff (p : Bool × Bool) :
    Orientations.entry p false = some 2 ↔ p = (false, true) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem fixed_special (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k)
    (hsp : ∀ b, (N b z).2 = false) (b : B) (hb : Fixed (rows N b)) :
    N b z = (true, false) := by
  have hn := hb z
  rcases he : N b z with ⟨a,s⟩
  have hs := hsp b
  rw [he] at hs
  cases s <;> cases a <;> simp_all [rows, Orientations.row, Orientations.entry]

theorem no_fixed_pair (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k)
    (hsp : ∀ b, (N b z).2 = false) : NoFixedPair (rows N) := by
  intro b c hb hc hbc
  have hbz := fixed_special N z hsp b hb
  have hcz := fixed_special N z hsp c hc
  have hlt := hbc z 0 0 ((entry_zero_iff _).mpr hbz) ((entry_zero_iff _).mpr hcz)
  exact (Nat.lt_irrefl 0) hlt

theorem degree_of_single (N : Orientations.NeighbourRow (Fin k))
    (h : ∀ i, N i = (true, false) ∨ N i = (false, true)) : degree N = k := by
  unfold degree
  have he : ∀ i, (if (N i).1 then 1 else 0) + (if (N i).2 then 1 else 0) = (1 : ℕ) := by
    intro i; rcases h i with hi | hi <;> simp [hi]
  simp [he]

/-- R07: a direct central obstruction has precisely the missing-a central
neighbourhood and two distinct degree-k outer rows adjacent to a. -/
theorem obstruction_shape (hk : 3 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false)
    (c : B) (hone : DirectOne (rows N) c) (hzero : DirectZero (rows N) c) :
    ∃ l u, l ≠ u ∧ Centre (N c) z ∧ degree (N l) = k ∧ degree (N u) = k ∧
      (N l z).1 = true ∧ (N u z).1 = true := by
  obtain ⟨hc, u, hu, hcu⟩ := hone
  obtain ⟨_, l, hl, hlc⟩ := hzero
  have hcone := hc
  obtain ⟨j, hj, _⟩ := hcone
  have hvals := central_triple_values (rows N l) (rows N c) (rows N u) j hl hc hu hj hlc hcu
  have hjz : j = z := by
    by_contra hne
    have hc1 := (hvals z (Ne.symm hne)).2.1
    have he := (entry_one_iff (N c z)).mp hc1
    have hs := hsp c
    simp [he] at hs
  subst j
  have hcz : N c z = (false, false) := (Orientations.entry_none_iff _ _).mp hj
  have hlz := fixed_special N z hsp l hl
  have huz := fixed_special N z hsp u hu
  have hlall : ∀ i, N l i = (true, false) := by
    intro i; by_cases hi : i = z
    · simpa [hi] using hlz
    · exact (entry_zero_iff _).mp (hvals i hi).1
  have huall : ∀ i, N u i = (true, false) ∨ N u i = (false, true) := by
    intro i; by_cases hi : i = z
    · exact Or.inl (by simpa [hi] using huz)
    · exact Or.inr ((entry_two_iff _).mp (hvals i hi).2.2)
  have hlu : l ≠ u := by
    intro he
    have hex : ∃ i : Fin k, i ≠ z := by
      by_cases hz : z = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hz]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hz⟩
    obtain ⟨i, hi⟩ := hex
    have hli := hlall i
    have hui := (entry_two_iff _).mp (hvals i hi).2.2
    rw [he, hui] at hli
    cases hli
  refine ⟨l, u, hlu, ?_, degree_of_single _ (fun i => Or.inl (hlall i)),
    degree_of_single _ huall, ?_, ?_⟩
  · intro i; by_cases hi : i = z
    · simpa [hi] using hcz
    · simpa [hi] using (entry_one_iff _).mp (hvals i hi).2.1
  · simp [hlz]
  · simp [huz]

theorem feasible_of_safe (hk : 4 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false) (hsafe : Safe N z) : Feasible (rows N) := by
  apply (feasible_iff_no_obstructions hk _).mpr
  refine ⟨no_fixed_pair N z hsp, ?_⟩
  rintro ⟨c, hone, hzero⟩
  obtain ⟨l,u,hlu,hc,hl,hu,hlz,huz⟩ := obstruction_shape (by omega) N z hsp c hone hzero
  rcases hsafe with hnone | hone
  · exact hnone ⟨c,hc⟩
  · exact hlu (hone l u hl hu hlz huz)

/-- The distinguished isolated endpoint also permits the three-pair case. -/
theorem feasible_of_safe_three (hk : 3 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false) (hsafe : Safe N z) : Feasible (rows N) := by
  have hrows : ∀ b, rows N b z = none ∨ rows N b z = some 0 := by
    intro b
    rcases he : N b z with ⟨a,s⟩
    have hs := hsp b
    rw [he] at hs
    cases s <;> cases a <;> simp_all [rows, Orientations.row, Orientations.entry]
  apply (Crown.SpecialRows.feasible_iff (rows N) z hrows hk).mpr
  refine ⟨no_fixed_pair N z hsp, ?_⟩
  rintro ⟨c, hone, hzero⟩
  obtain ⟨l,u,hlu,hc,hl,hu,hlz,huz⟩ := obstruction_shape hk N z hsp c hone hzero
  rcases hsafe with hnone | hone
  · exact hnone ⟨c,hc⟩
  · exact hlu (hone l u hl hu hlz huz)


end Crown.OddRanks

/- Source module Crown.OddSelection -/
/-! The vertex-selection argument of Section 6.2. Neighbourhoods may repeat:
the indexing type B retains the multiplicity of every vertex. -/

namespace Crown

theorem exists_safe_odd_vertex_three {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (k : ℕ) (hk : 3 ≤ k)
    (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (N : B → Finset A) :
    ∃ a : A, (¬ ∃ c : B, N c = Finset.univ.erase a) ∨
      ∀ l u : B, (N l).card = k → (N u).card = k →
        a ∈ N l → a ∈ N u → l = u := by
  classical
  by_cases hall : ∀ a : A, ∃ c : B, N c = Finset.univ.erase a
  · choose f hf using hall
    have hfi : Function.Injective f := by
      intro a b hab
      have he : Finset.univ.erase a = Finset.univ.erase b := by
        rw [← hf a, ← hf b, hab]
      exact (Finset.erase_inj _ (Finset.mem_univ a)).mp he
    let C : Finset B := Finset.univ.image f
    let F : Finset B := Finset.univ.filter (fun b => (N b).card = k)
    have hC : C.card = Fintype.card A := by simp [C, Finset.card_image_of_injective, hfi]
    have hFC : F ⊆ Finset.univ \ C := by
      intro b hb
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩
      intro hbc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbc
      have hdeg : (N (f a)).card = k := (Finset.mem_filter.mp hb).2
      rw [hf a, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hA] at hdeg
      omega
    have hF : F.card ≤ 2 := by
      have hle := Finset.card_le_card hFC
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hC] at hle
      omega
    by_cases hnonempty : F.Nonempty
    · obtain ⟨b, hb⟩ := hnonempty
      have hdeg : (N b).card = k := (Finset.mem_filter.mp hb).2
      have hsmall : (N b).card < (Finset.univ : Finset A).card := by
        rw [hdeg, Finset.card_univ, hA]
        omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      refine ⟨a, Or.inr ?_⟩
      intro l u hl hu hal hau
      have herase : (F.erase b).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hb]
        omega
      apply Finset.card_le_one.mp herase
      · apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
        intro h; subst l; exact ha hal
      · apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        intro h; subst u; exact ha hau
    · have hpos : 0 < (Finset.univ : Finset A).card := by
        rw [Finset.card_univ, hA]; omega
      obtain ⟨a, _⟩ := Finset.card_pos.mp hpos
      refine ⟨a, Or.inr ?_⟩
      intro l u hl _ _ _
      exact False.elim (hnonempty ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
  · push_neg at hall
    obtain ⟨a, ha⟩ := hall
    exact ⟨a, Or.inl (by simpa using ha)⟩

theorem exists_safe_odd_vertex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (k : ℕ) (hk : 4 ≤ k)
    (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (N : B → Finset A) :
    ∃ a : A, (¬ ∃ c : B, N c = Finset.univ.erase a) ∨
      ∀ l u : B, (N l).card = k → (N u).card = k →
        a ∈ N l → a ∈ N u → l = u :=
  exists_safe_odd_vertex_three k (by omega) hA hB N


end Crown

/- Source module Crown.OddGraphs -/
/-! R07--R09: an actual representation for the odd smaller part. The pairing
contains a prescribed real vertex and a fresh isolated vertex; both the
neighbourhood cardinality and the final graph are transported explicitly. -/

namespace Crown.OddGraphs
open scoped BigOperators

variable {k : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem exists_pairing (hk : 3 ≤ k) (hA : Fintype.card A = 2*k-1) (a : A)
    (z : Fin k) : ∃ e : (Fin k × Bool) ≃ Option A,
      e (z,false) = some a ∧ e (z,true) = none := by
  classical
  have hcard : Fintype.card (Fin k × Bool) = Fintype.card (Option A) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, hA]
    omega
  let e₀ := Fintype.equivOfCardEq hcard
  let e₁ := e₀.trans (Equiv.swap (e₀ (z,true)) none)
  have he₁ : e₁ (z,true) = none := by simp [e₁]
  have hne : e₁ (z,false) ≠ none := by
    intro hh
    have hp := e₁.injective (hh.trans he₁.symm)
    cases hp
  let e := e₁.trans (Equiv.swap (e₁ (z,false)) (some a))
  refine ⟨e, by simp [e], ?_⟩
  simp only [e, Equiv.trans_apply, he₁]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (by simp)

def optBit (M : A → B → Bool) (b : B) : Option A → Bool
  | none => false
  | some a => M a b

def pairedBits (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A) :
    B → Orientations.NeighbourRow (Fin k) :=
  fun b i => (optBit M b (e (i,false)), optBit M b (e (i,true)))

def neighbourhood (M : A → B → Bool) (b : B) : Finset A :=
  Finset.univ.filter (fun a => M a b = true)

theorem paired_degree (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A) (b : B) :
    OddRanks.degree (pairedBits M e b) = (neighbourhood M b).card := by
  classical
  have hs : OddRanks.degree (pairedBits M e b) =
      ∑ p : Fin k × Bool, if optBit M b (e p) then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [OddRanks.degree, pairedBits, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.add_comm _ _
  calc
    OddRanks.degree (pairedBits M e b) = _ := hs
    _ = ∑ p : Option A, if optBit M b p then 1 else 0 :=
      Equiv.sum_comp e (fun p => if optBit M b p then (1 : ℕ) else 0)
    _ = (neighbourhood M b).card := by
      rw [Fintype.sum_option]
      change 0 + (∑ a : A, if M a b = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun a => M a b = true)).card
      rw [Nat.zero_add]
      exact (Finset.card_filter (fun a => M a b = true) Finset.univ).symm

theorem centre_neighbourhood (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A)
    (a : A) (z : Fin k) (hez : e (z,false) = some a) (hed : e (z,true) = none)
    (b : B) (hc : OddRanks.Centre (pairedBits M e b) z) :
    neighbourhood M b = Finset.univ.erase a := by
  ext x
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  obtain ⟨⟨i,s⟩, hi⟩ := e.surjective (some x)
  have hcz := hc i
  by_cases hiz : i = z
  · subst i
    cases s with
    | false =>
      have hxa : x = a := Option.some.inj (hi.symm.trans hez)
      subst x
      have hz := congrArg Prod.fst hcz
      have hm : M a b = false := by simpa [pairedBits, hez, optBit] using hz
      simp [hm]
    | true => rw [hed] at hi; cases hi
  · have hxa : x ≠ a := by
      intro hxa
      have hp := e.injective (hi.trans (congrArg some hxa) |>.trans hez.symm)
      exact hiz (congrArg Prod.fst hp)
    have hm : M x b = true := by
      cases s with
      | false => simpa [pairedBits, hiz, hi, optBit] using congrArg Prod.fst hcz
      | true => simpa [pairedBits, hiz, hi, optBit] using congrArg Prod.snd hcz
    simp [hm, hxa]

theorem safe_pairedBits (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A)
    (a : A) (z : Fin k) (hez : e (z,false) = some a) (hed : e (z,true) = none)
    (hs : (¬ ∃ c, neighbourhood M c = Finset.univ.erase a) ∨
      ∀ l u, (neighbourhood M l).card = k → (neighbourhood M u).card = k →
        a ∈ neighbourhood M l → a ∈ neighbourhood M u → l = u) :
    OddRanks.Safe (pairedBits M e) z := by
  rcases hs with hn | hu
  · left
    rintro ⟨c,hc⟩
    exact hn ⟨c,centre_neighbourhood M e a z hez hed c hc⟩
  · right
    intro l u hl hu' hal hau
    apply hu l u
    · simpa only [paired_degree] using hl
    · simpa only [paired_degree] using hu'
    · simpa [neighbourhood, pairedBits, hez, optBit] using hal
    · simpa [neighbourhood, pairedBits, hez, optBit] using hau

def addDummyEmbedding : A ⊕ B ↪ Option A ⊕ B where
  toFun := Sum.map some id
  inj' := by intro a b h; cases a <;> cases b <;> simpa using h

/-- Every Boolean bipartite matrix with an odd part of size 2k−1 and at
most 2k+1 rows has an actual k-uniform representative, for k≥3. -/
theorem matrix_representable_three (k : ℕ) (hk : 3 ≤ k) (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (M : A → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) k := by
  classical
  obtain ⟨a,ha⟩ := Crown.exists_safe_odd_vertex_three k hk hA hB (neighbourhood M)
  let z : Fin k := ⟨0,by omega⟩
  obtain ⟨e,hez,hed⟩ := exists_pairing hk hA a z
  have hsp : ∀ b, (pairedBits M e b z).2 = false := by
    intro b; simp [pairedBits, hed, optBit]
  have hf := OddRanks.feasible_of_safe_three hk (pairedBits M e) z hsp
    (safe_pairedBits M e a z hez hed ha)
  obtain ⟨w,hw⟩ := Blocks.feasible_representable (by omega : 3 ≤ k) _ hf
  let es := BalancedLarge.alphabetSwap (B := B) (fun _ : Fin k => false)
  have hr := Crown.represents_equiv es (BalancedLarge.swap_adj (pairedBits M e) _) hw
  let et := Equiv.sumCongr e (Equiv.refl B)
  have ht : Crown.KRepresentable (BalancedLarge.matrixGraph (fun p b => optBit M b p)) k := by
    refine ⟨_, Crown.represents_equiv et ?_ hr⟩
    intro p q
    cases p with
    | inl p =>
      cases q with
      | inl q => rfl
      | inr q => cases p with | mk i s => cases s <;> rfl
    | inr p =>
      cases q with
      | inl q => cases q with | mk i s => cases s <;> rfl
      | inr q => rfl
  apply Crown.kRepresentable_of_inducedEmbedding addDummyEmbedding _ ht
  intro p q; cases p <;> cases q <;> rfl

theorem matrix_representable (k : ℕ) (hk : 4 ≤ k) (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (M : A → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) k :=
  matrix_representable_three k (by omega) hA hB M

/-- The five-by-seven finite case follows from the distinguished-coordinate argument. -/
theorem five_seven (M : Fin 5 → Fin 7 → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) 3 :=
  matrix_representable_three 3 (by decide) (by simp) (by simp) M


end Crown.OddGraphs

/- Source module Crown.GraphPadding -/
namespace Crown.GraphPadding
open Crown.BalancedLarge

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] in
theorem of_embeddings (f : A ↪ A') (g : B ↪ B') (k : ℕ)
    (h : ∀ M' : A' → B' → Bool, KRepresentable (matrixGraph M') k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) k := by
  classical
  let expanded : A' → B' → Bool := Function.extend f
    (fun a => Function.extend g (M a) (fun _ => false)) (fun _ _ => false)
  have hexp (a : A) (b : B) : expanded (f a) (g b) = M a b := by
    dsimp [expanded]
    rw [f.injective.extend_apply, g.injective.extend_apply]
  apply kRepresentable_of_inducedEmbedding (f.sumMap g) ?_ (h expanded)
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change M a b = true ↔ expanded (f a) (g b) = true
      rw [hexp]
  | inr a =>
    cases b with
    | inl b =>
      change M b a = true ↔ expanded (f b) (g a) = true
      rw [hexp]
    | inr b => rfl

theorem of_card_le (hA : Fintype.card A ≤ Fintype.card A')
    (hB : Fintype.card B ≤ Fintype.card B') (k : ℕ)
    (h : ∀ M' : A' → B' → Bool, KRepresentable (matrixGraph M') k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) k := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hA
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hB
  exact of_embeddings f g k h M

theorem baseline (k : ℕ) (hk : 2 ≤ k) (hA : Fintype.card A ≤ 2*k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) (k+1) := by
  apply of_card_le (A' := Fin (2*k)) (B' := B) (by simpa using hA) le_rfl
  exact Crown.Baseline.matrix_representable k hk

theorem at_most_four (hA : Fintype.card A ≤ 4) (M : A → B → Bool) :
    KRepresentable (matrixGraph M) 3 := baseline 2 (by decide) hA M

end Crown.GraphPadding

/- Source module Crown.PairingWords -/
/-! Transport of the block construction along an arbitrary pairing of one
part of a bipartite graph. The feasibility hypothesis is explicit here;
the counting and certificate arguments supply it in the applications. -/

namespace Crown.PairingWords

open Crown.BalancedLarge

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] {k : ℕ}

def neighbours (p : (Fin k × Bool) ≃ A) (M : A → B → Bool) :
    B → Orientations.NeighbourRow (Fin k) :=
  fun b i => (M (p (i, false)) b, M (p (i, true)) b)

theorem of_feasible (hk : 3 ≤ k) (p : (Fin k × Bool) ≃ A)
    (M : A → B → Bool)
    (h : Ranks.Feasible (fun b => Orientations.row (neighbours p M b) (fun _ => false))) :
    KRepresentable (matrixGraph M) k := by
  classical
  obtain ⟨w, hw⟩ := Blocks.feasible_representable hk _ h
  have hr : KRepresentable (rawGraph (neighbours p M)) k :=
    ⟨w.map (alphabetSwap (fun _ => false)),
      represents_equiv (alphabetSwap (fun _ => false))
        (swap_adj (neighbours p M) (fun _ => false)) hw⟩
  obtain ⟨v, hv⟩ := hr
  let e := Equiv.sumCongr p (Equiv.refl B)
  refine ⟨v.map e, represents_equiv e ?_ hv⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.PairingWords

/- Source module Crown.GraphAssembly -/
/-! The reduction of arbitrary part sizes to the balanced cases and the
five-by-seven case. The two outstanding inputs are explicit hypotheses of
these supporting lemmas. They are not assumptions of the final challenge. -/

namespace Crown.GraphAssembly
open Crown.BalancedLarge

def BalancedCases : Prop := ∀ k : ℕ, 3 ≤ k →
  ∀ M : Fin (2*k) → Fin (2*k) → Bool, KRepresentable (matrixGraph M) k

def FiveSevenCase : Prop :=
  ∀ M : Fin 5 → Fin 7 → Bool, KRepresentable (matrixGraph M) 3

theorem ordered_matrix_bound (hbalanced : BalancedCases) (hfive : FiveSevenCase)
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → B → Bool) (horder : Fintype.card A ≤ Fintype.card B)
    (hN : 9 ≤ Fintype.card A + Fintype.card B) :
    ∃ k, k ≤ quarterCeil (Fintype.card A + Fintype.card B) ∧
      KRepresentable (matrixGraph M) k := by
  by_cases hsmall : Fintype.card A ≤ 4
  · exact ⟨3, Arithmetic.small_parts_bound _ _ hN, GraphPadding.at_most_four hsmall M⟩
  by_cases heven : Fintype.card A % 2 = 0
  · let k := Fintype.card A / 2
    have hk : 3 ≤ k := by dsimp [k]; omega
    have hA : Fintype.card A = 2*k := by dsimp [k]; omega
    by_cases hB : Fintype.card B = 2*k
    · refine ⟨k, ?_, ?_⟩
      · simp [quarterCeil, hA, hB]; omega
      · apply GraphPadding.of_card_le (A' := Fin (2*k)) (B' := Fin (2*k))
          (by simp [hA]) (by simp [hB])
        exact hbalanced k hk
    · refine ⟨k+1, ?_, GraphPadding.baseline k (by omega) hA.le M⟩
      simpa [quarterCeil, hA] using Arithmetic.even_unbalanced_bound k
        (Fintype.card B) (by omega)
  · let k := (Fintype.card A + 1) / 2
    have hk : 3 ≤ k := by dsimp [k]; omega
    have hA : Fintype.card A = 2*k-1 := by dsimp [k]; omega
    by_cases hfar : 2*k+2 ≤ Fintype.card B
    · refine ⟨k+1, ?_, GraphPadding.baseline k (by omega) (by omega) M⟩
      simpa [quarterCeil, hA] using Arithmetic.odd_unbalanced_bound k
        (Fintype.card B) (by omega) hfar
    · have hceil : quarterCeil (Fintype.card A + Fintype.card B) = k := by
        simpa [quarterCeil, hA] using Arithmetic.odd_near_balanced_bound k
          (Fintype.card B) (by omega) (by omega) (by omega)
      refine ⟨k, hceil.ge, ?_⟩
      by_cases hk4 : 4 ≤ k
      · exact OddGraphs.matrix_representable k hk4 hA (by omega) M
      · have hk3 : k = 3 := by omega
        rw [hk3]
        apply GraphPadding.of_card_le (A' := Fin 5) (B' := Fin 7)
          (by simp only [Fintype.card_fin]; omega)
          (by simp only [Fintype.card_fin]; omega)
        exact hfive

theorem matrix_bound (hbalanced : BalancedCases) (hfive : FiveSevenCase)
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → B → Bool) (hN : 9 ≤ Fintype.card A + Fintype.card B) :
    ∃ k, k ≤ quarterCeil (Fintype.card A + Fintype.card B) ∧
      KRepresentable (matrixGraph M) k := by
  by_cases horder : Fintype.card A ≤ Fintype.card B
  · exact ordered_matrix_bound hbalanced hfive M horder hN
  · obtain ⟨k, hk, w, hw⟩ := ordered_matrix_bound hbalanced hfive
      (fun b a => M a b) (by omega) (by omega)
    refine ⟨k, by simpa [Nat.add_comm] using hk, w.map (Equiv.sumComm B A), ?_⟩
    apply represents_equiv (Equiv.sumComm B A) _ hw
    intro a b
    cases a <;> cases b <;> rfl

theorem graph_bound (hbalanced : BalancedCases) (hfive : FiveSevenCase)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (hN : 9 ≤ Fintype.card V) :
    ∃ k, k ≤ quarterCeil (Fintype.card V) ∧ KRepresentable G k := by
  classical
  obtain ⟨c, hc⟩ := hb
  let p : V → Prop := fun v => c v = 0
  let A := {v // p v}
  let B := {v // ¬p v}
  let e : A ⊕ B ≃ V := Equiv.sumCompl p
  let M : A → B → Bool := fun a b => decide (G.Adj a.val b.val)
  have hcard : Fintype.card A + Fintype.card B = Fintype.card V := by
    simpa using Fintype.card_congr e
  obtain ⟨k, hk, w, hw⟩ := matrix_bound hbalanced hfive M (by omega)
  refine ⟨k, by simpa [hcard] using hk, w.map e, represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val = 0 at ha
      change c b.val = 0 at hb
      exact hne (ha.trans hb.symm)
    | inr b =>
      change G.Adj a.val b.val ↔ decide (G.Adj a.val b.val) = true
      simp
  | inr a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ decide (G.Adj b.val a.val) = true
      simpa using G.adj_comm a.val b.val
    | inr b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val ≠ 0 at ha
      change c b.val ≠ 0 at hb
      change c a.val ≠ c b.val at hne
      omega


end Crown.GraphAssembly

/-!
# Balanced bipartite cases k = 4, 5, 6, 7 via direct ordered-pairing injections

Using `Ω k := (Fin k × Bool) ≃ Fin (2 * k)` (cardinality `(2 * k)!`) directly
avoids quotienting by `S_k` and yields exact elementary upper bounds for both
fixed-pair and central-triple obstructions across `k = 4, 5, 6, 7`. For `k = 4`
(the 8×8 balanced case), a sharp disjointness-graph analysis (Mantel's theorem
on triangle-free zero-set disjointness graphs, pair-charging of central triples,
and a one-line `S₂ × S₃` dichotomy) proves the union bound strictly below `8!`.
-/
namespace Crown.BalancedMid

open scoped BigOperators
open Crown.Ranks Crown.Orientations Crown.BalancedLarge

abbrev Ω (k : ℕ) := (Fin k × Bool) ≃ Fin (2 * k)

private theorem card_omega (k : ℕ) : Fintype.card (Ω k) = (2 * k).factorial := by
  have hcard : Fintype.card (Fin k × Bool) = Fintype.card (Fin (2 * k)) := by
    simp [Nat.mul_comm]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  simp [Nat.mul_comm]

private def restrictFinsetEquiv {α β : Type*} (p : α ≃ β) (s : Finset α) (t : Finset β)
    (hp : ∀ x, x ∈ s ↔ p x ∈ t) : s ≃ t where
  toFun x := ⟨p x.1, (hp x.1).mp x.2⟩
  invFun y := ⟨p.symm y.1, (hp (p.symm y.1)).mpr (by simpa using y.2)⟩
  left_inv x := Subtype.ext (p.symm_apply_apply x.1)
  right_inv y := Subtype.ext (p.apply_symm_apply y.1)

private theorem card_finset_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) {n : ℕ} (hs : s.card = n) (ht : t.card = n) :
    Fintype.card (s ≃ t) = n.factorial := by
  have h1 : Fintype.card s = n := (Fintype.card_coe s).trans hs
  have h2 : Fintype.card t = n := (Fintype.card_coe t).trans ht
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans h2.symm)), h1]

def rowOf {k : ℕ} (p : Ω k) (N : Fin (2 * k) → Bool) : Ranks.InitialRow (Fin k) :=
  fun i => Orientations.entry (N (p (i, false)), N (p (i, true))) false

def zeroSet {k : ℕ} (N : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => N v = false)

theorem zeroSet_injective {k : ℕ} : Function.Injective (zeroSet (k := k)) := by
  intro r s h
  funext v
  have hv : v ∈ zeroSet r ↔ v ∈ zeroSet s := by rw [h]
  simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  cases hr : r v <;> cases hs : s v <;> simp_all

def colA {k : ℕ} (N M : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => N v = true ∧ M v = true)

def colB {k : ℕ} (N M : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => N v = true ∧ M v = false)

def colC {k : ℕ} (N M : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => N v = false ∧ M v = true)

def colD {k : ℕ} (N M : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => N v = false ∧ M v = false)

private theorem col_card_sum {k : ℕ} (N M : Fin (2 * k) → Bool) :
    (colA N M).card + (colB N M).card + (colC N M).card + (colD N M).card = 2 * k := by
  have hAB_disj : Disjoint (colA N M) (colB N M) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [colA, colB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1.2] at h2
  have hCD_disj : Disjoint (colC N M) (colD N M) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [colC, colD, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1.2] at h2
  have hAB_eq : colA N M ∪ colB N M = Finset.univ.filter (fun v => N v = true) := by
    ext v
    simp only [colA, colB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M v <;> simp
  have hCD_eq : colC N M ∪ colD N M = Finset.univ.filter (fun v => N v = false) := by
    ext v
    simp only [colC, colD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases M v <;> simp
  have hdisj : Disjoint (colA N M ∪ colB N M) (colC N M ∪ colD N M) := by
    rw [hAB_eq, hCD_eq, Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp [h1] at h2
  have hunion : (colA N M ∪ colB N M) ∪ (colC N M ∪ colD N M) = Finset.univ := by
    rw [hAB_eq, hCD_eq]
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases N v <;> simp
  have hcard : ((colA N M ∪ colB N M) ∪ (colC N M ∪ colD N M)).card = 2 * k := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hAB_disj,
    Finset.card_union_of_disjoint hCD_disj] at hcard
  omega

private theorem colD_eq_empty_iff {k : ℕ} (N M : Fin (2 * k) → Bool) :
    colD N M = ∅ ↔ Disjoint (zeroSet N) (zeroSet M) := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.disjoint_left]
  simp only [colD, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]

private theorem colC_card_of_disjoint {k : ℕ} {N M : Fin (2 * k) → Bool}
    (hd : Disjoint (zeroSet N) (zeroSet M)) :
    (colC N M).card = (zeroSet N).card := by
  have heq : colC N M = zeroSet N := by
    ext v
    simp only [colC, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.left
    · intro hN
      refine ⟨hN, ?_⟩
      cases hM : M v with
      | true => rfl
      | false =>
        exfalso
        exact Finset.disjoint_left.mp hd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hN⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hM⟩)
  rw [heq]

private theorem colB_card_of_disjoint {k : ℕ} {N M : Fin (2 * k) → Bool}
    (hd : Disjoint (zeroSet N) (zeroSet M)) :
    (colB N M).card = (zeroSet M).card := by
  have heq : colB N M = zeroSet M := by
    ext v
    simp only [colB, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hM
      refine ⟨?_, hM⟩
      cases hN : N v with
      | true => rfl
      | false =>
        exfalso
        exact Finset.disjoint_left.mp hd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hN⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hM⟩)
  rw [heq]

/-! ### Fixed-pair obstruction bound on `Ω k` -/

def fixedDirectedPred {k : ℕ} (N M : Fin (2 * k) → Bool) (p : Ω k) : Prop :=
  Ranks.Fixed (rowOf p N) ∧ Ranks.Fixed (rowOf p M) ∧
    Ranks.PotentialBelow (rowOf p N) (rowOf p M)

noncomputable def fixedDirected (k : ℕ) (N M : Fin (2 * k) → Bool) : Finset (Ω k) := by
  classical
  exact Finset.univ.filter (fixedDirectedPred N M)

theorem mem_fixedDirected {k : ℕ} {N M : Fin (2 * k) → Bool} {p : Ω k} :
    p ∈ fixedDirected k N M ↔ fixedDirectedPred N M p := by
  classical
  simp [fixedDirected]

noncomputable def fixedEvent (k : ℕ) (N M : Fin (2 * k) → Bool) : Finset (Ω k) :=
  fixedDirected k N M ∪ fixedDirected k M N

private theorem fixed_step_iff (n0 n1 m0 m1 : Bool) :
    (Orientations.entry (n0, n1) false ≠ none ∧
     Orientations.entry (m0, m1) false ≠ none ∧
     Ranks.PotentialEntry (Orientations.entry (n0, n1) false)
       (Orientations.entry (m0, m1) false)) ↔
    ((n0 = true ∧ m0 = true ∧ n1 = false ∧ m1 = true) ∨
     (n0 = true ∧ m0 = false ∧ n1 = true ∧ m1 = true) ∨
     (n0 = true ∧ m0 = false ∧ n1 = false ∧ m1 = true)) := by
  revert n0 n1 m0 m1
  unfold Ranks.PotentialEntry
  decide

private def slotsA {k : ℕ} (S1 S2 : Finset (Fin k)) : Finset (Fin k × Bool) :=
  S1.image (fun i => (i, false)) ∪ S2.image (fun i => (i, true))

private def slotsB {k : ℕ} (S1 : Finset (Fin k)) : Finset (Fin k × Bool) :=
  (Finset.univ \ S1).image (fun i => (i, false))

private def slotsC {k : ℕ} (S2 : Finset (Fin k)) : Finset (Fin k × Bool) :=
  (Finset.univ \ S2).image (fun i => (i, true))

private theorem slotsA_card {k : ℕ} (S1 S2 : Finset (Fin k)) :
    (slotsA S1 S2).card = S1.card + S2.card := by
  have hd : Disjoint (S1.image (fun i => (i, false))) (S2.image (fun i => (i, true))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    cases hj
  rw [slotsA, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

private theorem slotsB_card {k : ℕ} (S1 : Finset (Fin k)) :
    (slotsB S1).card = k - S1.card := by
  rw [slotsB, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ, Fintype.card_fin]

private theorem slotsC_card {k : ℕ} (S2 : Finset (Fin k)) :
    (slotsC S2).card = k - S2.card := by
  rw [slotsC, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_sdiff_of_subset (Finset.subset_univ S2), Finset.card_univ, Fintype.card_fin]

private theorem fixedDirected_structural {k : ℕ} {N M : Fin (2 * k) → Bool} {p : Ω k}
    (hp : fixedDirectedPred N M p) :
    let I1 := Finset.univ.filter (fun i : Fin k => p (i, false) ∈ colA N M)
    let I2 := Finset.univ.filter (fun i : Fin k => p (i, true) ∈ colA N M)
    Disjoint (zeroSet N) (zeroSet M) ∧
    (colA N M).card ≤ k ∧ (colB N M).card ≤ k ∧ (colC N M).card ≤ k ∧
    Disjoint I1 I2 ∧
    I1.card = k - (colB N M).card ∧ I2.card = k - (colC N M).card ∧
    (∀ q : Fin k × Bool, q ∈ slotsA I1 I2 ↔ p q ∈ colA N M) ∧
    (∀ q : Fin k × Bool, q ∈ slotsB I1 ↔ p q ∈ colB N M) ∧
    (∀ q : Fin k × Bool, q ∈ slotsC I2 ↔ p q ∈ colC N M) := by
  intro I1 I2
  have hstep : ∀ i : Fin k,
      (N (p (i, false)) = true ∧ M (p (i, false)) = true ∧
        N (p (i, true)) = false ∧ M (p (i, true)) = true) ∨
      (N (p (i, false)) = true ∧ M (p (i, false)) = false ∧
        N (p (i, true)) = true ∧ M (p (i, true)) = true) ∨
      (N (p (i, false)) = true ∧ M (p (i, false)) = false ∧
        N (p (i, true)) = false ∧ M (p (i, true)) = true) := fun i =>
    (fixed_step_iff _ _ _ _).mp ⟨hp.1 i, hp.2.1 i, hp.2.2 i⟩
  have hdisj_nm : Disjoint (zeroSet N) (zeroSet M) := by
    rw [← colD_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [colD, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hstep i with h | h | h <;> cases s <;> simp_all
  have hcolD0 : (colD N M).card = 0 := by
    rw [(colD_eq_empty_iff N M).mpr hdisj_nm]; rfl
  have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 2 * k := by
    have := col_card_sum N M; omega
  have hI_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [I1, I2, colA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases hstep i with h | h | h <;> simp_all
  have hA : ∀ q : Fin k × Bool, q ∈ slotsA I1 I2 ↔ p q ∈ colA N M := by
    rintro ⟨i, s⟩
    simp only [slotsA, I1, I2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases s
    · constructor
      · rintro (⟨j, hj, hje⟩ | ⟨j, _, hje⟩)
        · cases (Prod.mk.inj hje).1; exact hj
        · cases (Prod.mk.inj hje).2
      · intro h; exact Or.inl ⟨i, h, rfl⟩
    · constructor
      · rintro (⟨j, _, hje⟩ | ⟨j, hj, hje⟩)
        · cases (Prod.mk.inj hje).2
        · cases (Prod.mk.inj hje).1; exact hj
      · intro h; exact Or.inr ⟨i, h, rfl⟩
  have hB : ∀ q : Fin k × Bool, q ∈ slotsB I1 ↔ p q ∈ colB N M := by
    rintro ⟨i, s⟩
    simp only [slotsB, I1, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, colA, colB]
    cases s
    · constructor
      · rintro ⟨j, hj, hje⟩
        cases (Prod.mk.inj hje).1
        rcases hstep i with h | h | h <;> simp_all
      · intro h
        refine ⟨i, ?_, rfl⟩
        intro h1; simp [h.2] at h1
    · constructor
      · rintro ⟨j, _, hje⟩; cases (Prod.mk.inj hje).2
      · intro h; rcases hstep i with h1 | h1 | h1 <;> simp_all
  have hC : ∀ q : Fin k × Bool, q ∈ slotsC I2 ↔ p q ∈ colC N M := by
    rintro ⟨i, s⟩
    simp only [slotsC, I2, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, colA, colC]
    cases s
    · constructor
      · rintro ⟨j, _, hje⟩; cases (Prod.mk.inj hje).2
      · intro h; rcases hstep i with h1 | h1 | h1 <;> simp_all
    · constructor
      · rintro ⟨j, hj, hje⟩
        cases (Prod.mk.inj hje).1
        rcases hstep i with h | h | h <;> simp_all
      · intro h
        refine ⟨i, ?_, rfl⟩
        intro h1; simp [h.1] at h1
  have hcA : I1.card + I2.card = (colA N M).card := by
    rw [← slotsA_card I1 I2]
    exact Finset.card_equiv p hA
  have hcB : k - I1.card = (colB N M).card := by
    rw [← slotsB_card I1]
    exact Finset.card_equiv p hB
  have hcC : k - I2.card = (colC N M).card := by
    rw [← slotsC_card I2]
    exact Finset.card_equiv p hC
  have hI12_le : I1.card + I2.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hI_disj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hI1_le : I1.card ≤ k := by omega
  have hI2_le : I2.card ≤ k := by omega
  refine ⟨hdisj_nm, by omega, by omega, by omega, hI_disj, by omega, by omega, hA, hB, hC⟩

theorem fixedDirected_card_le (k : ℕ) (N M : Fin (2 * k) → Bool) :
    (fixedDirected k N M).card ≤
      if Disjoint (zeroSet N) (zeroSet M) ∧
          (colA N M).card ≤ k ∧ (colB N M).card ≤ k ∧ (colC N M).card ≤ k then
        Nat.choose k (k - (colB N M).card) *
          Nat.choose (colB N M).card (k - (colC N M).card) *
          ((colA N M).card.factorial * (colB N M).card.factorial * (colC N M).card.factorial)
      else 0 := by
  by_cases hcond : Disjoint (zeroSet N) (zeroSet M) ∧
      (colA N M).card ≤ k ∧ (colB N M).card ≤ k ∧ (colC N M).card ≤ k
  · simp only [if_pos hcond]
    rcases hcond with ⟨hd, ha, hb, hc⟩
    have hD0 : (colD N M).card = 0 := by rw [(colD_eq_empty_iff N M).mpr hd]; rfl
    have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 2 * k := by
      have := col_card_sum N M; omega
    let f : Ω k → Finset (Fin k) × Finset (Fin k) := fun p =>
      (Finset.univ.filter (fun i : Fin k => p (i, false) ∈ colA N M),
       Finset.univ.filter (fun i : Fin k => p (i, true) ∈ colA N M))
    let T : Finset (Finset (Fin k) × Finset (Fin k)) :=
      ((Finset.univ : Finset (Fin k)).powersetCard (k - (colB N M).card)).biUnion fun S1 =>
        ((Finset.univ \ S1).powersetCard (k - (colC N M).card)).image fun S2 => (S1, S2)
    have hmaps : (fixedDirected k N M : Set (Ω k)).MapsTo f T := by
      intro p hp
      have hst := fixedDirected_structural (mem_fixedDirected.mp hp)
      simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.mem_image, Finset.subset_univ, true_and]
      refine ⟨(f p).1, hst.2.2.2.2.2.1, (f p).2, ⟨?_, hst.2.2.2.2.2.2.1⟩, rfl⟩
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
        Finset.disjoint_right.mp hst.2.2.2.2.1 hi⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ pair ∈ T,
        ((fixedDirected k N M).filter (fun p => f p = pair)).card ≤
          (colA N M).card.factorial * (colB N M).card.factorial * (colC N M).card.factorial := by
      intro pair hpair
      rcases pair with ⟨S1, S2⟩
      simp only [T, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image,
        Finset.subset_univ, true_and] at hpair
      obtain ⟨S1', hS1', S2', ⟨hS2sub, hS2'⟩, hpairEq⟩ := hpair
      cases hpairEq
      have hsA : (slotsA S1 S2).card = (colA N M).card := by
        rw [slotsA_card, hS1', hS2']; omega
      have hsB : (slotsB S1).card = (colB N M).card := by
        rw [slotsB_card, hS1']; omega
      have hsC : (slotsC S2).card = (colC N M).card := by
        rw [slotsC_card, hS2']; omega
      let F := (fixedDirected k N M).filter (fun p => f p = (S1, S2))
      let Target := (slotsA S1 S2 ≃ colA N M) × (slotsB S1 ≃ colB N M) × (slotsC S2 ≃ colC N M)
      classical
      let g : Ω k → Target := fun p =>
        if hp : p ∈ F then
          let hst := fixedDirected_structural (mem_fixedDirected.mp (Finset.mem_filter.mp hp).1)
          have hfp : f p = (S1, S2) := (Finset.mem_filter.mp hp).2
          have h1 : Finset.univ.filter (fun i : Fin k => p (i, false) ∈ colA N M) = S1 :=
            congrArg Prod.fst hfp
          have h2 : Finset.univ.filter (fun i : Fin k => p (i, true) ∈ colA N M) = S2 :=
            congrArg Prod.snd hfp
          (restrictFinsetEquiv p (slotsA S1 S2) (colA N M)
              (by rw [← h1, ← h2]; exact hst.2.2.2.2.2.2.2.1),
           restrictFinsetEquiv p (slotsB S1) (colB N M)
              (by rw [← h1]; exact hst.2.2.2.2.2.2.2.2.1),
           restrictFinsetEquiv p (slotsC S2) (colC N M)
              (by rw [← h2]; exact hst.2.2.2.2.2.2.2.2.2))
        else
          (Fintype.equivOfCardEq ((Fintype.card_coe _).trans hsA |>.trans (Fintype.card_coe _).symm),
           Fintype.equivOfCardEq ((Fintype.card_coe _).trans hsB |>.trans (Fintype.card_coe _).symm),
           Fintype.equivOfCardEq ((Fintype.card_coe _).trans hsC |>.trans (Fintype.card_coe _).symm))
      have hinj : (F : Set (Ω k)).InjOn g := by
        intro p1 hp1 p2 hp2 hEq
        have h1mem : p1 ∈ F := hp1
        have h2mem : p2 ∈ F := hp2
        simp only [g, dif_pos h1mem, dif_pos h2mem] at hEq
        obtain ⟨hEq1, hEq23⟩ := Prod.mk.inj hEq
        obtain ⟨hEq2, hEq3⟩ := Prod.mk.inj hEq23
        ext q
        rcases q with ⟨i, s⟩
        cases s
        · by_cases hi : i ∈ S1
          · have hq : (i, false) ∈ slotsA S1 S2 :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
            have hv : p1 (i, false) = p2 (i, false) := by
              simpa [restrictFinsetEquiv] using
                congrArg (fun e : slotsA S1 S2 ≃ colA N M => (e ⟨(i, false), hq⟩).1) hEq1
            exact congrArg Fin.val hv
          · have hq : (i, false) ∈ slotsB S1 :=
              Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
            have hv : p1 (i, false) = p2 (i, false) := by
              simpa [restrictFinsetEquiv] using
                congrArg (fun e : slotsB S1 ≃ colB N M => (e ⟨(i, false), hq⟩).1) hEq2
            exact congrArg Fin.val hv
        · by_cases hi : i ∈ S2
          · have hq : (i, true) ∈ slotsA S1 S2 :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
            have hv : p1 (i, true) = p2 (i, true) := by
              simpa [restrictFinsetEquiv] using
                congrArg (fun e : slotsA S1 S2 ≃ colA N M => (e ⟨(i, true), hq⟩).1) hEq1
            exact congrArg Fin.val hv
          · have hq : (i, true) ∈ slotsC S2 :=
              Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
            have hv : p1 (i, true) = p2 (i, true) := by
              simpa [restrictFinsetEquiv] using
                congrArg (fun e : slotsC S2 ≃ colC N M => (e ⟨(i, true), hq⟩).1) hEq3
            exact congrArg Fin.val hv
      have hle := Finset.card_le_card_of_injOn g (t := (Finset.univ : Finset Target))
        (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ] at hle
      have hTcard : Fintype.card Target =
          (colA N M).card.factorial * (colB N M).card.factorial * (colC N M).card.factorial := by
        simp only [Target, Fintype.card_prod,
          card_finset_equiv (slotsA S1 S2) (colA N M) hsA rfl,
          card_finset_equiv (slotsB S1) (colB N M) hsB rfl,
          card_finset_equiv (slotsC S2) (colC N M) hsC rfl, mul_assoc]
      exact hle.trans hTcard.le
    have hTcard_le : T.card ≤
        Nat.choose k (k - (colB N M).card) * Nat.choose (colB N M).card (k - (colC N M).card) := by
      calc
        T.card ≤ ∑ S1 ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - (colB N M).card),
            (((Finset.univ \ S1).powersetCard (k - (colC N M).card)).image
              (fun S2 => (S1, S2))).card := Finset.card_biUnion_le
        _ ≤ ∑ S1 ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - (colB N M).card),
            Nat.choose (colB N M).card (k - (colC N M).card) := by
          apply Finset.sum_le_sum
          intro S1 hS1
          have hS1c : S1.card = k - (colB N M).card := (Finset.mem_powersetCard.mp hS1).2
          have hsdiff : (Finset.univ \ S1).card = (colB N M).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ,
              Fintype.card_fin, hS1c]
            omega
          exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard, hsdiff])
        _ = Nat.choose k (k - (colB N M).card) *
              Nat.choose (colB N M).card (k - (colC N M).card) := by
          simp [Finset.card_powersetCard]
    calc
      ∑ pair ∈ T, ((fixedDirected k N M).filter (fun p => f p = pair)).card
        ≤ ∑ _pair ∈ T, ((colA N M).card.factorial * (colB N M).card.factorial *
            (colC N M).card.factorial) := Finset.sum_le_sum hfiber
      _ = T.card * ((colA N M).card.factorial * (colB N M).card.factorial *
            (colC N M).card.factorial) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hTcard_le
  · simp only [if_neg hcond, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hst := fixedDirected_structural (mem_fixedDirected.mp hp)
    exact hcond ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩

private theorem fixedFormula_symm (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k)
    (hsum : a + b + c = 2 * k) :
    Nat.choose k (k - b) * Nat.choose b (k - c) * (a.factorial * b.factorial * c.factorial) =
      Nat.choose k (k - c) * Nat.choose c (k - b) * (a.factorial * c.factorial * b.factorial) := by
  have h1 : Nat.choose k (k - b) * ((k - b).factorial * b.factorial) = k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k b)
    have hsub : k - (k - b) = b := by omega
    rw [hsub, mul_assoc] at h
    exact h
  have h2 : Nat.choose b (k - c) * ((k - c).factorial * (k - a).factorial) = b.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k - c ≤ b by omega)
    have hsub : b - (k - c) = k - a := by omega
    rw [hsub, mul_assoc] at h
    exact h
  have h3 : Nat.choose k (k - c) * ((k - c).factorial * c.factorial) = k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k c)
    have hsub : k - (k - c) = c := by omega
    rw [hsub, mul_assoc] at h
    exact h
  have h4 : Nat.choose c (k - b) * ((k - b).factorial * (k - a).factorial) = c.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k - b ≤ c by omega)
    have hsub : c - (k - b) = k - a := by omega
    rw [hsub, mul_assoc] at h
    exact h
  have hpos : 0 < (k - b).factorial * (k - c).factorial * (k - a).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hL : Nat.choose k (k - b) * Nat.choose b (k - c) *
      ((k - b).factorial * (k - c).factorial * (k - a).factorial) = k.factorial := by
    calc
      _ = (Nat.choose k (k - b) * (k - b).factorial) *
            (Nat.choose b (k - c) * ((k - c).factorial * (k - a).factorial)) := by ring
      _ = Nat.choose k (k - b) * ((k - b).factorial * b.factorial) := by rw [h2]; ring
      _ = k.factorial := h1
  have hR : Nat.choose k (k - c) * Nat.choose c (k - b) *
      ((k - b).factorial * (k - c).factorial * (k - a).factorial) = k.factorial := by
    calc
      _ = (Nat.choose k (k - c) * (k - c).factorial) *
            (Nat.choose c (k - b) * ((k - b).factorial * (k - a).factorial)) := by ring
      _ = Nat.choose k (k - c) * ((k - c).factorial * c.factorial) := by rw [h4]; ring
      _ = k.factorial := h3
  calc
    _ = (Nat.choose k (k - b) * Nat.choose b (k - c) *
          ((k - b).factorial * (k - c).factorial * (k - a).factorial)) *
          (a.factorial * b.factorial * c.factorial) := by ring
    _ = k.factorial * (a.factorial * b.factorial * c.factorial) := by rw [hL]
    _ = (Nat.choose k (k - c) * Nat.choose c (k - b) *
          ((k - b).factorial * (k - c).factorial * (k - a).factorial)) *
          (a.factorial * c.factorial * b.factorial) := by rw [hR]; ring
    _ = _ := by ring

theorem fixedEvent_card_le (k : ℕ) (N M : Fin (2 * k) → Bool) :
    (fixedEvent k N M).card ≤
      if Disjoint (zeroSet N) (zeroSet M) ∧
          (colA N M).card ≤ k ∧ (colB N M).card ≤ k ∧ (colC N M).card ≤ k then
        2 * (Nat.choose k (k - (colB N M).card) *
          Nat.choose (colB N M).card (k - (colC N M).card) *
          ((colA N M).card.factorial * (colB N M).card.factorial * (colC N M).card.factorial))
      else 0 := by
  have hswapA : colA M N = colA N M := by ext v; simp [colA, and_comm]
  have hswapB : colB M N = colC N M := by ext v; simp [colB, colC, and_comm]
  have hswapC : colC M N = colB N M := by ext v; simp [colB, colC, and_comm]
  have h1 := fixedDirected_card_le k N M
  have h2 := fixedDirected_card_le k M N
  have hU : (fixedEvent k N M).card ≤ (fixedDirected k N M).card + (fixedDirected k M N).card :=
    Finset.card_union_le ..
  by_cases hcond : Disjoint (zeroSet N) (zeroSet M) ∧
      (colA N M).card ≤ k ∧ (colB N M).card ≤ k ∧ (colC N M).card ≤ k
  · have hcond' : Disjoint (zeroSet M) (zeroSet N) ∧
        (colA M N).card ≤ k ∧ (colB M N).card ≤ k ∧ (colC M N).card ≤ k := by
      rw [hswapA, hswapB, hswapC]
      exact ⟨hcond.1.symm, hcond.2.1, hcond.2.2.2, hcond.2.2.1⟩
    simp only [if_pos hcond] at h1 ⊢
    simp only [if_pos hcond'] at h2
    simp only [hswapA, hswapB, hswapC] at h2
    have hD0 : (colD N M).card = 0 := by rw [(colD_eq_empty_iff N M).mpr hcond.1]; rfl
    have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 2 * k := by
      have := col_card_sum N M; omega
    have hsym := fixedFormula_symm k (colA N M).card (colB N M).card (colC N M).card
      hcond.2.1 hcond.2.2.1 hcond.2.2.2 hsum
    rw [← hsym] at h2
    omega
  · have hcond' : ¬ (Disjoint (zeroSet M) (zeroSet N) ∧
        (colA M N).card ≤ k ∧ (colB M N).card ≤ k ∧ (colC M N).card ≤ k) := by
      rw [hswapA, hswapB, hswapC]
      intro h; exact hcond ⟨h.1.symm, h.2.1, h.2.2.2, h.2.2.1⟩
    simp only [if_neg hcond] at h1 ⊢
    simp only [if_neg hcond'] at h2
    omega

/-! ### Central-triple obstruction bound on `Ω k` -/

def tripleDirectedPred {k : ℕ} (L C U : Fin (2 * k) → Bool) (p : Ω k) : Prop :=
  Ranks.Fixed (rowOf p L) ∧ Ranks.OneStar (rowOf p C) ∧ Ranks.Fixed (rowOf p U) ∧
    Ranks.PotentialBelow (rowOf p L) (rowOf p C) ∧
    Ranks.PotentialBelow (rowOf p C) (rowOf p U)

noncomputable def tripleDirected (k : ℕ) (L C U : Fin (2 * k) → Bool) : Finset (Ω k) := by
  classical
  exact Finset.univ.filter (tripleDirectedPred L C U)

theorem mem_tripleDirected {k : ℕ} {L C U : Fin (2 * k) → Bool} {p : Ω k} :
    p ∈ tripleDirected k L C U ↔ tripleDirectedPred L C U p := by
  classical
  simp [tripleDirected]

noncomputable def tripleEvent (k : ℕ) (L C U : Fin (2 * k) → Bool) : Finset (Ω k) :=
  tripleDirected k L C U ∪ tripleDirected k U C L

def tripleSL {k : ℕ} (L C U : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => C v = true ∧ L v = true ∧ U v = false)

def tripleSU {k : ℕ} (L C U : Fin (2 * k) → Bool) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun v => C v = true ∧ L v = false ∧ U v = true)

private theorem tripleDirected_structural {k : ℕ} {L C U : Fin (2 * k) → Bool} {p : Ω k}
    (hp : tripleDirectedPred L C U p) :
    ∃ j : Fin k, rowOf p C j = none ∧
      (∀ s : Bool, p (j, s) ∈ zeroSet C) ∧
      (∀ v, v ∈ zeroSet C ↔ ∃ s : Bool, p (j, s) = v) ∧
      (∀ v, v ∈ tripleSL L C U ↔ ∃ i : Fin k, i ≠ j ∧ p (i, false) = v) ∧
      (∀ v, v ∈ tripleSU L C U ↔ ∃ i : Fin k, i ≠ j ∧ p (i, true) = v) ∧
      (zeroSet C).card = 2 ∧
      (tripleSL L C U).card = k - 1 ∧
      (tripleSU L C U).card = k - 1 ∧
      zeroSet L \ zeroSet C = tripleSU L C U ∧
      zeroSet U \ zeroSet C = tripleSL L C U ∧
      (zeroSet L ∩ zeroSet C).card ≤ 1 ∧
      (zeroSet U ∩ zeroSet C).card ≤ 1 ∧
      ((zeroSet L).card = k - 1 ∨ (zeroSet L).card = k) ∧
      ((zeroSet U).card = k - 1 ∨ (zeroSet U).card = k) := by
  obtain ⟨hL, hC, hU, hLC, hCU⟩ := hp
  obtain ⟨j, hj, huniq⟩ := hC
  have hvals := Ranks.central_triple_values (rowOf p L) (rowOf p C) (rowOf p U) j
    hL ⟨j, hj, huniq⟩ hU hj hLC hCU
  have hCj : C (p (j, false)) = false ∧ C (p (j, true)) = false := by
    have := (Orientations.entry_none_iff (C (p (j, false)), C (p (j, true))) false).mp hj
    exact Prod.mk.inj this
  have hoff : ∀ i : Fin k, i ≠ j →
      L (p (i, false)) = true ∧ L (p (i, true)) = false ∧
      C (p (i, false)) = true ∧ C (p (i, true)) = true ∧
      U (p (i, false)) = false ∧ U (p (i, true)) = true := by
    intro i hij
    obtain ⟨h0, h1, h2⟩ := hvals i hij
    have eL : (L (p (i, false)), L (p (i, true))) = (true, false) :=
      (OddRanks.entry_zero_iff _).mp h0
    have eC : (C (p (i, false)), C (p (i, true))) = (true, true) :=
      (OddRanks.entry_one_iff _).mp h1
    have eU : (U (p (i, false)), U (p (i, true))) = (false, true) :=
      (OddRanks.entry_two_iff _).mp h2
    exact ⟨(Prod.mk.inj eL).1, (Prod.mk.inj eL).2, (Prod.mk.inj eC).1,
      (Prod.mk.inj eC).2, (Prod.mk.inj eU).1, (Prod.mk.inj eU).2⟩
  have hZC_iff : ∀ v, v ∈ zeroSet C ↔ ∃ s : Bool, p (j, s) = v := by
    intro v
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      by_cases hij : i = j
      · subst i; exact ⟨s, rfl⟩
      · cases s
        · simp [(hoff i hij).2.2.1] at hv
        · simp [(hoff i hij).2.2.2.1] at hv
    · rintro ⟨s', hs'⟩
      obtain ⟨hij, hss⟩ := Prod.mk.inj (p.injective hs')
      rw [← hij, ← hss]
      cases s' <;> simp [hCj]
  have hSL_iff : ∀ v, v ∈ tripleSL L C U ↔ ∃ i : Fin k, i ≠ j ∧ p (i, false) = v := by
    intro v
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [tripleSL, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hCv, hLv, hUv⟩
      have hij : i ≠ j := by
        intro he; subst i; cases s <;> simp [hCj] at hCv
      cases s
      · exact ⟨i, hij, rfl⟩
      · simp [(hoff i hij).2.1] at hLv
    · rintro ⟨i', hi', hEq⟩
      obtain ⟨hii, hfs⟩ := Prod.mk.inj (p.injective hEq)
      rw [← hii, ← hfs]
      have ho := hoff i' hi'
      exact ⟨ho.2.2.1, ho.1, ho.2.2.2.2.1⟩
  have hSU_iff : ∀ v, v ∈ tripleSU L C U ↔ ∃ i : Fin k, i ≠ j ∧ p (i, true) = v := by
    intro v
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [tripleSU, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hCv, hLv, hUv⟩
      have hij : i ≠ j := by
        intro he; subst i; cases s <;> simp [hCj] at hCv
      cases s
      · simp [(hoff i hij).1] at hLv
      · exact ⟨i, hij, rfl⟩
    · rintro ⟨i', hi', hEq⟩
      obtain ⟨hii, hts⟩ := Prod.mk.inj (p.injective hEq)
      rw [← hii, ← hts]
      have ho := hoff i' hi'
      exact ⟨ho.2.2.2.1, ho.2.1, ho.2.2.2.2.2⟩
  have hcZC : (zeroSet C).card = 2 := by
    have heq : zeroSet C = Finset.univ.image (fun s : Bool => p (j, s)) := by
      ext v
      simp only [hZC_iff, Finset.mem_image, Finset.mem_univ, true_and]
    rw [heq, Finset.card_image_of_injective _ (fun s1 s2 h => (Prod.mk.inj (p.injective h)).2)]
    simp
  have hcSL : (tripleSL L C U).card = k - 1 := by
    have heq : tripleSL L C U = (Finset.univ.erase j).image (fun i : Fin k => p (i, false)) := by
      ext v; simp [hSL_iff]
    rw [heq, Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj (p.injective h)).1),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hcSU : (tripleSU L C U).card = k - 1 := by
    have heq : tripleSU L C U = (Finset.univ.erase j).image (fun i : Fin k => p (i, true)) := by
      ext v; simp [hSU_iff]
    rw [heq, Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj (p.injective h)).1),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsdiffL : zeroSet L \ zeroSet C = tripleSU L C U := by
    ext v
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [Finset.mem_sdiff, zeroSet, tripleSU, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst i; cases s <;> simp [hCj]
    · have ho := hoff i hij
      cases s <;> simp [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]
  have hsdiffU : zeroSet U \ zeroSet C = tripleSL L C U := by
    ext v
    obtain ⟨⟨i, s⟩, rfl⟩ := p.surjective v
    simp only [Finset.mem_sdiff, zeroSet, tripleSL, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst i; cases s <;> simp [hCj]
    · have ho := hoff i hij
      cases s <;> simp [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]
  have hLj : L (p (j, false)) = true ∨ L (p (j, true)) = true := by
    have hne : (L (p (j, false)), L (p (j, true))) ≠ (false, false) := fun h =>
      hL j ((Orientations.entry_none_iff _ false).mpr h)
    cases h0 : L (p (j, false)) <;> cases h1 : L (p (j, true)) <;> simp_all
  have hUj : U (p (j, false)) = true ∨ U (p (j, true)) = true := by
    have hne : (U (p (j, false)), U (p (j, true))) ≠ (false, false) := fun h =>
      hU j ((Orientations.entry_none_iff _ false).mpr h)
    cases h0 : U (p (j, false)) <;> cases h1 : U (p (j, true)) <;> simp_all
  have hinterL : (zeroSet L ∩ zeroSet C).card ≤ 1 := by
    rcases hLj with ht | ht
    · have hsub : zeroSet L ∩ zeroSet C ⊆ {p (j, true)} := by
        intro v hv
        simp only [Finset.mem_inter, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨s, rfl⟩ := (hZC_iff v).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩)
        cases s
        · simp [ht] at hv
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : zeroSet L ∩ zeroSet C ⊆ {p (j, false)} := by
        intro v hv
        simp only [Finset.mem_inter, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨s, rfl⟩ := (hZC_iff v).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩)
        cases s
        · exact Finset.mem_singleton_self _
        · simp [ht] at hv
      exact (Finset.card_le_card hsub).trans (by simp)
  have hinterU : (zeroSet U ∩ zeroSet C).card ≤ 1 := by
    rcases hUj with ht | ht
    · have hsub : zeroSet U ∩ zeroSet C ⊆ {p (j, true)} := by
        intro v hv
        simp only [Finset.mem_inter, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨s, rfl⟩ := (hZC_iff v).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩)
        cases s
        · simp [ht] at hv
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : zeroSet U ∩ zeroSet C ⊆ {p (j, false)} := by
        intro v hv
        simp only [Finset.mem_inter, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨s, rfl⟩ := (hZC_iff v).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩)
        cases s
        · exact Finset.mem_singleton_self _
        · simp [ht] at hv
      exact (Finset.card_le_card hsub).trans (by simp)
  have hcardL : (zeroSet L).card = k - 1 ∨ (zeroSet L).card = k := by
    have h := Finset.card_sdiff_add_card_inter (zeroSet L) (zeroSet C)
    have := j.isLt
    rw [hsdiffL, hcSU] at h
    omega
  have hcardU : (zeroSet U).card = k - 1 ∨ (zeroSet U).card = k := by
    have h := Finset.card_sdiff_add_card_inter (zeroSet U) (zeroSet C)
    have := j.isLt
    rw [hsdiffU, hcSL] at h
    omega
  exact ⟨j, hj, fun s => (hZC_iff _).mpr ⟨s, rfl⟩, hZC_iff, hSL_iff, hSU_iff,
    hcZC, hcSL, hcSU, hsdiffL, hsdiffU, hinterL, hinterU, hcardL, hcardU⟩

theorem tripleDirected_card_le (k : ℕ) (L C U : Fin (2 * k) → Bool) :
    (tripleDirected k L C U).card ≤
      2 * k * (k - 1).factorial * (k - 1).factorial := by
  by_cases hne : (tripleDirected k L C U).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨j0, _, _, _, _, _, hcZC, hcSL, hcSU, _, _, _, _, _, _⟩ :=
      tripleDirected_structural (mem_tripleDirected.mp hp0)
    classical
    let starIdx : Ω k → Fin k := fun p =>
      if h : ∃ j, rowOf p C j = none then Classical.choose h else j0
    have hstar : ∀ p ∈ tripleDirected k L C U, rowOf p C (starIdx p) = none := by
      intro p hp
      obtain ⟨j, hj, _⟩ := tripleDirected_structural (mem_tripleDirected.mp hp)
      have hex : ∃ j, rowOf p C j = none := ⟨j, hj⟩
      simp only [starIdx, dif_pos hex]
      exact Classical.choose_spec hex
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin k)))
      (f := starIdx) (fun _ _ => Finset.mem_univ _)]
    have hfiber : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        ((tripleDirected k L C U).filter (fun p => starIdx p = j)).card ≤
          2 * (k - 1).factorial * (k - 1).factorial := by
      intro j _
      let F := (tripleDirected k L C U).filter (fun p => starIdx p = j)
      let J := (Finset.univ : Finset (Fin k)).erase j
      have hJcard : J.card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      let Target := ((Finset.univ : Finset Bool) ≃ zeroSet C) ×
        (J ≃ tripleSL L C U) × (J ≃ tripleSU L C U)
      have hBoolCard : (Finset.univ : Finset Bool).card = 2 := by simp
      let g : Ω k → Target := fun p =>
        if hp : p ∈ F then
          have htd := mem_tripleDirected.mp (Finset.mem_filter.mp hp).1
          have hst := tripleDirected_structural htd
          have hjp : starIdx p = j := (Finset.mem_filter.mp hp).2
          have hj_eq : Classical.choose hst = j := by
            have h1 := (Classical.choose_spec hst).1
            have h2 := hstar p (Finset.mem_filter.mp hp).1
            rw [hjp] at h2
            obtain ⟨j0, hj0, huniq⟩ := htd.2.1
            exact (huniq _ h1).trans (huniq _ h2).symm
          let spec := Classical.choose_spec hst
          have hZ : ∀ s : Bool, s ∈ (Finset.univ : Finset Bool) ↔ p (j, s) ∈ zeroSet C := by
            intro s; simp only [Finset.mem_univ, true_iff]
            rw [← hj_eq]; exact spec.2.1 s
          have hZbij : Function.Bijective (fun s : (Finset.univ : Finset Bool) =>
              (⟨p (j, s.1), (hZ s.1).mp s.2⟩ : zeroSet C)) := by
            refine ⟨fun a b h => Subtype.ext (Prod.mk.inj (p.injective (congrArg Subtype.val h))).2, ?_⟩
            rintro ⟨v, hv⟩
            obtain ⟨s, hs⟩ := (spec.2.2.1 v).mp hv
            exact ⟨⟨s, Finset.mem_univ s⟩, Subtype.ext (by dsimp only; rw [← hj_eq]; exact hs)⟩
          have hLbij : Function.Bijective (fun i : J =>
              (⟨p (i.1, false), (spec.2.2.2.1 _).mpr ⟨i.1, by rw [hj_eq]; exact (Finset.mem_erase.mp i.2).1, rfl⟩⟩ :
                tripleSL L C U)) := by
            refine ⟨fun a b h => Subtype.ext (Prod.mk.inj (p.injective (congrArg Subtype.val h))).1, ?_⟩
            rintro ⟨v, hv⟩
            obtain ⟨i, hi, hiv⟩ := (spec.2.2.2.1 v).mp hv
            rw [hj_eq] at hi
            exact ⟨⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, Subtype.ext hiv⟩
          have hUbij : Function.Bijective (fun i : J =>
              (⟨p (i.1, true), (spec.2.2.2.2.1 _).mpr ⟨i.1, by rw [hj_eq]; exact (Finset.mem_erase.mp i.2).1, rfl⟩⟩ :
                tripleSU L C U)) := by
            refine ⟨fun a b h => Subtype.ext (Prod.mk.inj (p.injective (congrArg Subtype.val h))).1, ?_⟩
            rintro ⟨v, hv⟩
            obtain ⟨i, hi, hiv⟩ := (spec.2.2.2.2.1 v).mp hv
            rw [hj_eq] at hi
            exact ⟨⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, Subtype.ext hiv⟩
          (Equiv.ofBijective _ hZbij, Equiv.ofBijective _ hLbij, Equiv.ofBijective _ hUbij)
        else
          (Fintype.equivOfCardEq ((Fintype.card_coe _).trans hBoolCard |>.trans ((Fintype.card_coe _).trans hcZC).symm),
           Fintype.equivOfCardEq ((Fintype.card_coe _).trans hJcard |>.trans ((Fintype.card_coe _).trans hcSL).symm),
           Fintype.equivOfCardEq ((Fintype.card_coe _).trans hJcard |>.trans ((Fintype.card_coe _).trans hcSU).symm))
      have hinj : (F : Set (Ω k)).InjOn g := by
        intro p1 hp1 p2 hp2 hEq
        have h1m : p1 ∈ F := hp1
        have h2m : p2 ∈ F := hp2
        simp only [g, dif_pos h1m, dif_pos h2m] at hEq
        obtain ⟨hEq1, hEq23⟩ := Prod.mk.inj hEq
        obtain ⟨hEq2, hEq3⟩ := Prod.mk.inj hEq23
        ext q
        rcases q with ⟨i, s⟩
        by_cases hij : i = j
        · subst i
          have hv := congrArg (fun e : (Finset.univ : Finset Bool) ≃ zeroSet C =>
            (e ⟨s, Finset.mem_univ s⟩).1) hEq1
          change p1 (j, s) = p2 (j, s) at hv
          exact congrArg Fin.val hv
        · have hiJ : i ∈ J := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
          cases s
          · have hv := congrArg (fun e : J ≃ tripleSL L C U => (e ⟨i, hiJ⟩).1) hEq2
            change p1 (i, false) = p2 (i, false) at hv
            exact congrArg Fin.val hv
          · have hv := congrArg (fun e : J ≃ tripleSU L C U => (e ⟨i, hiJ⟩).1) hEq3
            change p1 (i, true) = p2 (i, true) at hv
            exact congrArg Fin.val hv
      have hle := Finset.card_le_card_of_injOn g (t := (Finset.univ : Finset Target))
        (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ] at hle
      have hTcard : Fintype.card Target = 2 * (k - 1).factorial * (k - 1).factorial := by
        simp only [Target, Fintype.card_prod,
          card_finset_equiv (Finset.univ : Finset Bool) (zeroSet C) hBoolCard hcZC,
          card_finset_equiv J (tripleSL L C U) hJcard hcSL,
          card_finset_equiv J (tripleSU L C U) hJcard hcSU]
        change 2 * ((k - 1).factorial * (k - 1).factorial) = _
        ring
      exact hle.trans hTcard.le
    calc
      ∑ j : Fin k, ((tripleDirected k L C U).filter (fun p => starIdx p = j)).card
        ≤ ∑ _j : Fin k, (2 * (k - 1).factorial * (k - 1).factorial) := Finset.sum_le_sum hfiber
      _ = k * (2 * (k - 1).factorial * (k - 1).factorial) := by simp
      _ = 2 * k * (k - 1).factorial * (k - 1).factorial := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem tripleEvent_card_le (k : ℕ) (L C U : Fin (2 * k) → Bool) :
    (tripleEvent k L C U).card ≤
      4 * k * (k - 1).factorial * (k - 1).factorial := by
  have h1 := tripleDirected_card_le k L C U
  have h2 := tripleDirected_card_le k U C L
  have hU : (tripleEvent k L C U).card ≤ (tripleDirected k L C U).card + (tripleDirected k U C L).card :=
    Finset.card_union_le ..
  have h2x : 2 * k * (k - 1).factorial * (k - 1).factorial +
      2 * k * (k - 1).factorial * (k - 1).factorial =
      4 * k * (k - 1).factorial * (k - 1).factorial := by ring
  omega

/-! ### Balanced cases `k = 5, 6, 7` -/

private theorem fixed5_bound :
    ∀ a b : Fin 6, a.val + b.val ≤ 10 → 10 - (a.val + b.val) ≤ 5 →
      2 * (Nat.choose 5 (5 - b.val) * Nat.choose b.val (5 - (10 - (a.val + b.val))) *
        (a.val.factorial * b.val.factorial * (10 - (a.val + b.val)).factorial)) ≤ 51840 := by
  decide

private theorem fixed6_bound :
    ∀ a b : Fin 7, a.val + b.val ≤ 12 → 12 - (a.val + b.val) ≤ 6 →
      2 * (Nat.choose 6 (6 - b.val) * Nat.choose b.val (6 - (12 - (a.val + b.val))) *
        (a.val.factorial * b.val.factorial * (12 - (a.val + b.val)).factorial)) ≤ 2488320 := by
  decide

private theorem fixed7_bound :
    ∀ a b : Fin 8, a.val + b.val ≤ 14 → 14 - (a.val + b.val) ≤ 7 →
      2 * (Nat.choose 7 (7 - b.val) * Nat.choose b.val (7 - (14 - (a.val + b.val))) *
        (a.val.factorial * b.val.factorial * (14 - (a.val + b.val)).factorial)) ≤ 145152000 := by
  decide

private theorem cand5_bound : ∀ d : Fin 11, d.val * Nat.choose (10 - d.val) 2 ≤ 63 := by decide
private theorem cand6_bound : ∀ d : Fin 13, d.val * Nat.choose (12 - d.val) 2 ≤ 112 := by decide
private theorem cand7_bound : ∀ d : Fin 15, d.val * Nat.choose (14 - d.val) 2 ≤ 180 := by decide

private theorem exists_feasible_mid (k : ℕ) (hk : 5 ≤ k) (fBound tCand : ℕ)
    (hfb : ∀ N M : Fin (2 * k) → Bool, (fixedEvent k N M).card ≤ fBound)
    (htc : ∀ d : ℕ, d ≤ 2 * k → d * Nat.choose (2 * k - d) 2 ≤ tCand)
    (hsum : Nat.choose (2 * k) 2 * fBound +
      tCand * (4 * k * (k - 1).factorial * (k - 1).factorial) < (2 * k).factorial)
    (N : Fin (2 * k) → Fin (2 * k) → Bool) :
    ∃ p : Ω k, Ranks.Feasible (fun b => rowOf p (N b)) := by
  classical
  let pairs := (Finset.univ : Finset (Fin (2 * k))).powersetCard 2
  let centres := (Finset.univ : Finset (Fin (2 * k))).filter (fun c => (zeroSet (N c)).card = 2)
  let triples := centres ×ˢ centresᶜ.powersetCard 2
  let badPair : Finset (Fin (2 * k)) → Finset (Ω k) := fun pair =>
    Finset.univ.filter fun p =>
      ∃ l ∈ pair, ∃ u ∈ pair, l ≠ u ∧ fixedDirectedPred (N l) (N u) p
  let badTriple : Fin (2 * k) × Finset (Fin (2 * k)) → Finset (Ω k) := fun tr =>
    Finset.univ.filter fun p =>
      ∃ l ∈ tr.2, ∃ u ∈ tr.2, l ≠ u ∧ tripleDirectedPred (N l) (N tr.1) (N u) p
  have hbp : ∀ pair ∈ pairs, (badPair pair).card ≤ fBound := by
    intro pair hpair
    obtain ⟨l, u, hlu, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpair).2
    have hsub : badPair {l, u} ⊆ fixedEvent k (N l) (N u) := by
      intro p hp
      simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hp
      obtain ⟨a, ha, b, hb, hab, hfix⟩ := hp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact Finset.mem_union_left _ (mem_fixedDirected.mpr hfix)
      · exact Finset.mem_union_right _ (mem_fixedDirected.mpr hfix)
      · exact False.elim (hab rfl)
    exact (Finset.card_le_card hsub).trans (hfb (N l) (N u))
  have hbt : ∀ tr ∈ triples,
      (badTriple tr).card ≤ 4 * k * (k - 1).factorial * (k - 1).factorial := by
    intro tr htr
    rcases tr with ⟨c, pair⟩
    have hp := (Finset.mem_product.mp htr).2
    obtain ⟨l, u, hlu, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    have hsub : badTriple (c, {l, u}) ⊆ tripleEvent k (N l) (N c) (N u) := by
      intro p hp
      simp only [badTriple, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hp
      obtain ⟨a, ha, b, hb, hab, htrp⟩ := hp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact Finset.mem_union_left _ (mem_tripleDirected.mpr htrp)
      · exact Finset.mem_union_right _ (mem_tripleDirected.mpr htrp)
      · exact False.elim (hab rfl)
    exact (Finset.card_le_card hsub).trans (tripleEvent_card_le k (N l) (N c) (N u))
  have hpair_sum : (∑ pair ∈ pairs, (badPair pair).card) ≤ Nat.choose (2 * k) 2 * fBound := by
    calc
      _ ≤ ∑ _pair ∈ pairs, fBound := Finset.sum_le_sum hbp
      _ = pairs.card * fBound := by simp
      _ = Nat.choose (2 * k) 2 * fBound := by simp [pairs, Finset.card_powersetCard]
  have htr_card : triples.card ≤ tCand := by
    have hd : centres.card ≤ 2 * k := (Finset.card_le_univ centres).trans (by simp)
    have hEq : triples.card = centres.card * Nat.choose (2 * k - centres.card) 2 := by
      simp [triples, Finset.card_product, Finset.card_powersetCard, Finset.card_compl]
    rw [hEq]
    exact htc centres.card hd
  have htr_sum : (∑ tr ∈ triples, (badTriple tr).card) ≤
      tCand * (4 * k * (k - 1).factorial * (k - 1).factorial) := by
    calc
      _ ≤ ∑ _tr ∈ triples, (4 * k * (k - 1).factorial * (k - 1).factorial) :=
        Finset.sum_le_sum hbt
      _ = triples.card * (4 * k * (k - 1).factorial * (k - 1).factorial) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ htr_card
  have hlt : (∑ pair ∈ pairs, (badPair pair).card) + (∑ tr ∈ triples, (badTriple tr).card) <
      (Finset.univ : Finset (Ω k)).card := by
    rw [Finset.card_univ, card_omega]
    omega
  obtain ⟨p, _, hp_pairs, hp_triples⟩ := Counting.exists_avoiding_two_families
    pairs triples (Finset.univ : Finset (Ω k)) badPair badTriple hlt
  refine ⟨p, (Ranks.feasible_iff_no_obstructions (by omega : 4 ≤ k) _).mpr ⟨?_, ?_⟩⟩
  · intro l u hl hu hpot
    by_cases hlu : l = u
    · subst u
      have h0 := (Ranks.fixed_fixed_comparison hl hl false false).mpr hpot ⟨0, by omega⟩
      exact Nat.lt_irrefl _ h0
    · apply hp_pairs {l, u} (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hlu]⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, l, by simp, u, by simp, hlu, hl, hu, hpot⟩
  · rintro ⟨c, ⟨hc, u, hu, hcu⟩, ⟨_, l, hl, hlc⟩⟩
    have htrp : tripleDirectedPred (N l) (N c) (N u) p := ⟨hl, hc, hu, hlc, hcu⟩
    obtain ⟨_, _, _, _, _, _, hcC, hcSL, _, _, _, _, _, hcL, hcU⟩ := tripleDirected_structural htrp
    have hlu : l ≠ u := by
      intro he; subst u
      have hpos : 0 < (tripleSL (N l) (N c) (N l)).card := by rw [hcSL]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      simp only [tripleSL, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [hv.2.1] at hv
    have hc_mem : c ∈ centres := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcC⟩
    have hl_not : l ∈ centresᶜ := by
      simp only [Finset.mem_compl, centres, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcL with h | h <;> omega
    have hu_not : u ∈ centresᶜ := by
      simp only [Finset.mem_compl, centres, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcU with h | h <;> omega
    have htr_mem : (c, ({l, u} : Finset (Fin (2 * k)))) ∈ triples := by
      apply Finset.mem_product.mpr
      refine ⟨hc_mem, Finset.mem_powersetCard.mpr ⟨?_, by simp [hlu]⟩⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    apply hp_triples (c, {l, u}) htr_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, l, by simp, u, by simp, hlu, htrp⟩

theorem matrix_representable5 (M : Fin 10 → Fin 10 → Bool) :
    Crown.KRepresentable (matrixGraph M) 5 := by
  obtain ⟨p, hp⟩ := exists_feasible_mid 5 (by decide) 51840 63
    (fun N M => by
      have hle := fixedEvent_card_le 5 N M
      split_ifs at hle with hcond
      · rcases hcond with ⟨hd, ha, hb5, hc5⟩
        have hD0 : (colD N M).card = 0 := by rw [(colD_eq_empty_iff N M).mpr hd]; rfl
        have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 10 := by
          have := col_card_sum N M; omega
        have hb := fixed5_bound ⟨(colA N M).card, by omega⟩ ⟨(colB N M).card, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        have hcEq : (colC N M).card = 10 - ((colA N M).card + (colB N M).card) := by omega
        rw [← hcEq] at hb
        exact hle.trans hb
      · exact hle.trans (Nat.zero_le _))
    (fun d hd => cand5_bound ⟨d, by omega⟩)
    (by decide)
    (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) p M hp

theorem matrix_representable6 (M : Fin 12 → Fin 12 → Bool) :
    Crown.KRepresentable (matrixGraph M) 6 := by
  obtain ⟨p, hp⟩ := exists_feasible_mid 6 (by decide) 2488320 112
    (fun N M => by
      have hle := fixedEvent_card_le 6 N M
      split_ifs at hle with hcond
      · rcases hcond with ⟨hd, ha, hb6, hc6⟩
        have hD0 : (colD N M).card = 0 := by rw [(colD_eq_empty_iff N M).mpr hd]; rfl
        have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 12 := by
          have := col_card_sum N M; omega
        have hb := fixed6_bound ⟨(colA N M).card, by omega⟩ ⟨(colB N M).card, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        have hcEq : (colC N M).card = 12 - ((colA N M).card + (colB N M).card) := by omega
        rw [← hcEq] at hb
        exact hle.trans hb
      · exact hle.trans (Nat.zero_le _))
    (fun d hd => cand6_bound ⟨d, by omega⟩)
    (by decide)
    (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) p M hp

theorem matrix_representable7 (M : Fin 14 → Fin 14 → Bool) :
    Crown.KRepresentable (matrixGraph M) 7 := by
  obtain ⟨p, hp⟩ := exists_feasible_mid 7 (by decide) 145152000 180
    (fun N M => by
      have hle := fixedEvent_card_le 7 N M
      split_ifs at hle with hcond
      · rcases hcond with ⟨hd, ha, hb7, hc7⟩
        have hD0 : (colD N M).card = 0 := by rw [(colD_eq_empty_iff N M).mpr hd]; rfl
        have hsum : (colA N M).card + (colB N M).card + (colC N M).card = 14 := by
          have := col_card_sum N M; omega
        have hb := fixed7_bound ⟨(colA N M).card, by omega⟩ ⟨(colB N M).card, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        have hcEq : (colC N M).card = 14 - ((colA N M).card + (colB N M).card) := by omega
        rw [← hcEq] at hb
        exact hle.trans hb
      · exact hle.trans (Nat.zero_le _))
    (fun d hd => cand7_bound ⟨d, by omega⟩)
    (by decide)
    (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) p M hp

/-! ### Balanced case `k = 4` (8×8): pure combinatorial proof via Mantel + dichotomy -/

private theorem mantel_triangle_free {α : Type*} [DecidableEq α] (T : Finset α)
    (R : α → α → Prop) [DecidableRel R]
    [DecidablePred (fun p : Finset α => ∃ x ∈ p, ∃ y ∈ p, R x y)]
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (htf : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, R x y → R y z → ¬ R x z) :
    4 * ((T.powersetCard 2).filter (fun p => ∃ x ∈ p, ∃ y ∈ p, R x y)).card ≤ T.card * T.card := by
  let E := (T.powersetCard 2).filter (fun p => ∃ x ∈ p, ∃ y ∈ p, R x y)
  by_cases hT : T.Nonempty
  · let deg : α → ℕ := fun v => (T.filter (fun u => R v u)).card
    obtain ⟨v, hvT, hvmax⟩ := Finset.exists_max_image T deg hT
    let Nv := T.filter (fun u => R v u)
    let U := T \ Nv
    have hNv_sub : Nv ⊆ T := Finset.filter_subset _ _
    have hUcard : U.card + Nv.card = T.card := Finset.card_sdiff_add_card_eq_card hNv_sub
    let F : Finset (Finset α) :=
      U.biUnion (fun x => (T.filter (fun y => R x y)).image (fun y => ({x, y} : Finset α)))
    have hE_sub : E ⊆ F := by
      intro p hp
      have hpc := (Finset.mem_filter.mp hp).1
      have hpR := (Finset.mem_filter.mp hp).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpc).2
      have hsub := (Finset.mem_powersetCard.mp hpc).1
      have haT : a ∈ T := hsub (by simp)
      have hbT : b ∈ T := hsub (by simp)
      have hRab : R a b := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hpR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hirr _ hxy)
        · exact hxy
        · exact hsym _ _ hxy
        · exact False.elim (hirr _ hxy)
      by_cases haN : a ∈ Nv
      · have hbN : b ∉ Nv := by
          intro hbN
          exact htf v hvT a haT b hbT (Finset.mem_filter.mp haN).2 hRab
            (Finset.mem_filter.mp hbN).2
        apply Finset.mem_biUnion.mpr
        refine ⟨b, Finset.mem_sdiff.mpr ⟨hbT, hbN⟩, Finset.mem_image.mpr ⟨a,
          Finset.mem_filter.mpr ⟨haT, hsym a b hRab⟩, ?_⟩⟩
        ext w; simp [or_comm]
      · apply Finset.mem_biUnion.mpr
        refine ⟨a, Finset.mem_sdiff.mpr ⟨haT, haN⟩, Finset.mem_image.mpr ⟨b,
          Finset.mem_filter.mpr ⟨hbT, hRab⟩, rfl⟩⟩
    have hEle : E.card ≤ U.card * Nv.card := by
      calc
        E.card ≤ F.card := Finset.card_le_card hE_sub
        _ ≤ ∑ x ∈ U, ((T.filter (fun y => R x y)).image (fun y => ({x, y} : Finset α))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ x ∈ U, deg x := Finset.sum_le_sum (fun x _ => Finset.card_image_le)
        _ ≤ ∑ _x ∈ U, deg v := Finset.sum_le_sum (fun x hx => hvmax x (Finset.mem_sdiff.mp hx).1)
        _ = U.card * Nv.card := by simp [deg, Nv]
    have hquad : 4 * (U.card * Nv.card) ≤ T.card * T.card := by
      have h1 : (U.card : ℤ) + Nv.card = T.card := by exact_mod_cast hUcard
      have hsq : 0 ≤ ((U.card : ℤ) - Nv.card) * ((U.card : ℤ) - Nv.card) := mul_self_nonneg _
      have hZ : 4 * ((U.card : ℤ) * Nv.card) ≤ (T.card : ℤ) * T.card := by nlinarith
      exact_mod_cast hZ
    exact (Nat.mul_le_mul_left 4 hEle).trans hquad
  · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hTe
    simp [E]

private theorem fixed4_values :
    ∀ a b : Fin 5, a.val + b.val ≤ 8 → 8 - (a.val + b.val) ≤ 4 →
      let c := 8 - (a.val + b.val)
      let v := 2 * (Nat.choose 4 (4 - b.val) * Nat.choose b.val (4 - c) *
        (a.val.factorial * b.val.factorial * c.factorial))
      v ≤ (if (b.val = 3 ∧ c = 3) ∨ (b.val = 3 ∧ c = 2) ∨ (b.val = 2 ∧ c = 3) then 1728 else 1152) := by
  decide

private theorem fixedEvent4_bound (r s : Fin (2 * 4) → Bool) :
    (fixedEvent 4 r s).card ≤
      if Disjoint (zeroSet r) (zeroSet s) ∧
          (zeroSet r).card ≤ 4 ∧ (zeroSet s).card ≤ 4 ∧
          4 ≤ (zeroSet r).card + (zeroSet s).card then
        if ((zeroSet r).card = 3 ∧ (zeroSet s).card = 3) ∨
            ((zeroSet r).card = 3 ∧ (zeroSet s).card = 2) ∨
            ((zeroSet r).card = 2 ∧ (zeroSet s).card = 3) then 1728 else 1152
      else 0 := by
  have hle := fixedEvent_card_le 4 r s
  by_cases hd : Disjoint (zeroSet r) (zeroSet s)
  · have hD0 : (colD r s).card = 0 := by rw [(colD_eq_empty_iff r s).mpr hd]; rfl
    have hB : (colB r s).card = (zeroSet s).card := colB_card_of_disjoint hd
    have hC : (colC r s).card = (zeroSet r).card := colC_card_of_disjoint hd
    have hsum : (colA r s).card + (zeroSet s).card + (zeroSet r).card = 8 := by
      have := col_card_sum r s; omega
    by_cases hsz : (zeroSet r).card ≤ 4 ∧ (zeroSet s).card ≤ 4 ∧
        4 ≤ (zeroSet r).card + (zeroSet s).card
    · rcases hsz with ⟨hr4, hs4, hrs4⟩
      have hcond : Disjoint (zeroSet r) (zeroSet s) ∧
          (colA r s).card ≤ 4 ∧ (colB r s).card ≤ 4 ∧ (colC r s).card ≤ 4 :=
        ⟨hd, by omega, by omega, by omega⟩
      have hcond2 : Disjoint (zeroSet r) (zeroSet s) ∧
          (zeroSet r).card ≤ 4 ∧ (zeroSet s).card ≤ 4 ∧
          4 ≤ (zeroSet r).card + (zeroSet s).card := ⟨hd, hr4, hs4, hrs4⟩
      simp only [if_pos hcond] at hle
      simp only [if_pos hcond2]
      have hv := fixed4_values ⟨(colA r s).card, by omega⟩ ⟨(colB r s).card, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
      have hcEq : (colC r s).card = 8 - ((colA r s).card + (colB r s).card) := by omega
      dsimp only at hv
      have hiff : ((colB r s).card = 3 ∧ 8 - ((colA r s).card + (colB r s).card) = 3) ∨
          ((colB r s).card = 3 ∧ 8 - ((colA r s).card + (colB r s).card) = 2) ∨
          ((colB r s).card = 2 ∧ 8 - ((colA r s).card + (colB r s).card) = 3) ↔
          (((zeroSet r).card = 3 ∧ (zeroSet s).card = 3) ∨
          ((zeroSet r).card = 3 ∧ (zeroSet s).card = 2) ∨
          ((zeroSet r).card = 2 ∧ (zeroSet s).card = 3)) := by omega
      have hite : (if ((colB r s).card = 3 ∧ 8 - ((colA r s).card + (colB r s).card) = 3) ∨
            ((colB r s).card = 3 ∧ 8 - ((colA r s).card + (colB r s).card) = 2) ∨
            ((colB r s).card = 2 ∧ 8 - ((colA r s).card + (colB r s).card) = 3) then 1728 else 1152) =
          (if ((zeroSet r).card = 3 ∧ (zeroSet s).card = 3) ∨
            ((zeroSet r).card = 3 ∧ (zeroSet s).card = 2) ∨
            ((zeroSet r).card = 2 ∧ (zeroSet s).card = 3) then 1728 else 1152) :=
        if_congr hiff rfl rfl
      have hLHS : 2 * (Nat.choose 4 (4 - (colB r s).card) *
            Nat.choose (colB r s).card (4 - (colC r s).card) *
            ((colA r s).card.factorial * (colB r s).card.factorial * (colC r s).card.factorial)) =
          2 * (Nat.choose 4 (4 - (colB r s).card) *
            Nat.choose (colB r s).card (4 - (8 - ((colA r s).card + (colB r s).card))) *
            ((colA r s).card.factorial * (colB r s).card.factorial *
              (8 - ((colA r s).card + (colB r s).card)).factorial)) := by
        rw [hcEq]
      exact hle.trans (hLHS.le.trans (hv.trans hite.le))
    · have hcond : ¬ (Disjoint (zeroSet r) (zeroSet s) ∧
          (colA r s).card ≤ 4 ∧ (colB r s).card ≤ 4 ∧ (colC r s).card ≤ 4) := by
        rintro ⟨_, hA4, hB4, hC4⟩; exact hsz ⟨by omega, by omega, by omega⟩
      simp only [if_neg hcond] at hle
      have hcond2 : ¬ (Disjoint (zeroSet r) (zeroSet s) ∧
          (zeroSet r).card ≤ 4 ∧ (zeroSet s).card ≤ 4 ∧
          4 ≤ (zeroSet r).card + (zeroSet s).card) := fun h => hsz ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      simp only [if_neg hcond2]
      exact hle
  · have h1 : ¬ (Disjoint (zeroSet r) (zeroSet s) ∧
        (colA r s).card ≤ 4 ∧ (colB r s).card ≤ 4 ∧ (colC r s).card ≤ 4) := fun h => hd h.1
    have h2 : ¬ (Disjoint (zeroSet r) (zeroSet s) ∧
        (zeroSet r).card ≤ 4 ∧ (zeroSet s).card ≤ 4 ∧
        4 ≤ (zeroSet r).card + (zeroSet s).card) := fun h => hd h.1
    simp only [if_neg h1] at hle
    simp only [if_neg h2]
    exact hle

set_option maxHeartbeats 1000000 in
private theorem four_arith_case0 :
    ∀ a01 a2 a3 a4 : Fin 9, a01.val + a2.val + a3.val + a4.val ≤ 8 →
      1152 * min ((a3.val + a4.val) * (a3.val + a4.val) / 4)
          (a3.val * a4.val + a4.val * (a4.val - 1) / 2) +
        1728 * (a2.val * a3.val) + 1152 * (a2.val * (a2.val - 1) / 2) +
        1152 * (a2.val * a4.val) + 1152 * (a01.val * (a3.val + a4.val)) < 40320 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem four_arith_case1A :
    ∀ a01 a2 a3 a4 : Fin 9, a01.val + a2.val + a3.val + a4.val ≤ 8 →
      1152 * (a3.val / 2) + 1152 * ((a3.val + a4.val) * (a3.val + a4.val) / 4) +
        1728 * (a2.val * a3.val - if a2.val = 0 then 0 else a2.val - 1) +
        1152 * (a2.val * (a2.val - 1) / 2) +
        1152 * (a2.val * a4.val) + 1152 * (a01.val * (a3.val + a4.val)) < 40320 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem four_arith_case1B :
    ∀ a01 a2 a3 a4 : Fin 9, a01.val + a2.val + a3.val + a4.val ≤ 8 → 2 ≤ a3.val →
      1152 * (a3.val * a3.val / 4) + 1152 * ((a3.val + a4.val) * (a3.val + a4.val) / 4) +
        1728 * (a2.val * (a3.val - 1)) + 1152 * (a2.val * (a2.val - 1) / 2) +
        1152 * (a2.val * a4.val) + 1152 * (a01.val * (a3.val + a4.val)) < 40320 := by
  decide +kernel

private theorem four_arith_combine (a01 a2 a3 a4 e33 e34 e44 e23 : ℕ)
    (hsum : a01 + a2 + a3 + a4 ≤ 8)
    (hm3 : 4 * e33 ≤ a3 * a3)
    (hm34 : 4 * (e33 + e34 + e44) ≤ (a3 + a4) * (a3 + a4))
    (he34 : e34 ≤ a3 * a4)
    (he44 : e44 ≤ a4 * (a4 - 1) / 2)
    (he23 : e23 ≤ a2 * a3)
    (hA : 1 ≤ e33 → 1 ≤ a2 → e23 + (a2 - 1) ≤ a2 * a3)
    (hB : 2 * e33 ≤ a3 ∨ (1 ≤ a3 → e23 + a2 ≤ a2 * a3)) :
    2304 * e33 + 1152 * (e34 + e44) + 1728 * e23 + 1152 * (a2 * (a2 - 1) / 2) +
      1152 * (a2 * a4) + 1152 * (a01 * (a3 + a4)) < 40320 := by
  have hm3' : e33 ≤ a3 * a3 / 4 := by omega
  have hm34' : e33 + e34 + e44 ≤ (a3 + a4) * (a3 + a4) / 4 := by omega
  rcases Nat.eq_zero_or_pos e33 with rfl | he33_pos
  · have hmin : e34 + e44 ≤ min ((a3 + a4) * (a3 + a4) / 4) (a3 * a4 + a4 * (a4 - 1) / 2) :=
      le_min (by omega) (by omega)
    have h0 := four_arith_case0 ⟨a01, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ ⟨a4, by omega⟩
      (by dsimp; omega)
    dsimp only at h0
    have hmul : 1728 * e23 ≤ 1728 * (a2 * a3) := Nat.mul_le_mul_left 1728 he23
    omega
  · rcases hB with hB1 | hB2
    · have h1 := four_arith_case1A ⟨a01, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ ⟨a4, by omega⟩
        (by dsimp; omega)
      dsimp only at h1
      have hhalf : e33 ≤ a3 / 2 := by omega
      have he23' : e23 ≤ a2 * a3 - if a2 = 0 then 0 else a2 - 1 := by
        by_cases ha2 : a2 = 0
        · simp [ha2] at he23 ⊢; exact he23
        · simp only [if_neg ha2]
          have := hA he33_pos (by omega)
          omega
      have hmul : 1728 * e23 ≤ 1728 * (a2 * a3 - if a2 = 0 then 0 else a2 - 1) :=
        Nat.mul_le_mul_left 1728 he23'
      omega
    · have ha3_ge2 : 2 ≤ a3 := by
        by_contra hlt
        have : a3 ≤ 1 := by omega
        have : a3 * a3 ≤ 1 := by nlinarith
        omega
      have h2 := four_arith_case1B ⟨a01, by omega⟩ ⟨a2, by omega⟩ ⟨a3, by omega⟩ ⟨a4, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
      dsimp only at h2
      have he23' : e23 ≤ a2 * (a3 - 1) := by
        have hstep := hB2 (by omega)
        have hmul_sub : a2 * (a3 - 1) + a2 = a2 * a3 := by
          cases a3 with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        omega
      have hmul : 1728 * e23 ≤ 1728 * (a2 * (a3 - 1)) := Nat.mul_le_mul_left 1728 he23'
      omega

set_option maxHeartbeats 800000 in
theorem exists_feasible_four_set (S : Finset (Fin (2 * 4) → Bool)) (hS : S.card ≤ 8) :
    ∃ p : Ω 4, Ranks.Feasible (fun r : S => rowOf p r.1) := by
  classical
  let S01 := S.filter (fun r => (zeroSet r).card ≤ 1)
  let S2  := S.filter (fun r => (zeroSet r).card = 2)
  let S3  := S.filter (fun r => (zeroSet r).card = 3)
  let S4  := S.filter (fun r => (zeroSet r).card = 4)
  have hS_sum : S01.card + S2.card + S3.card + S4.card ≤ 8 := by
    have hd012 : Disjoint S01 S2 := Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [S01, S2, Finset.mem_filter] at h1 h2
      have := h1.2; have := h2.2; omega
    have hd012_3 : Disjoint (S01 ∪ S2) S3 := Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [S01, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h2
      have := h2.2; rcases h1 with h1 | h1 <;> (have := h1.2; omega)
    have hd0123_4 : Disjoint (S01 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [S01, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h1 h2
      have := h2.2; rcases h1 with (h1 | h1) | h1 <;> (have := h1.2; omega)
    have hsub : S01 ∪ S2 ∪ S3 ∪ S4 ⊆ S := by
      intro r hr
      simp only [S01, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at hr
      rcases hr with ((h | h) | h) | h <;> exact h.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd0123_4, Finset.card_union_of_disjoint hd012_3,
      Finset.card_union_of_disjoint hd012] at hc
    exact hc.trans hS
  let E33 := (S3.powersetCard 2).filter (fun pair =>
    ∃ r ∈ pair, ∃ s ∈ pair, r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
  let E44 := (S4.powersetCard 2).filter (fun pair =>
    ∃ r ∈ pair, ∃ s ∈ pair, r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
  let E22 := (S2.powersetCard 2).filter (fun pair =>
    ∃ r ∈ pair, ∃ s ∈ pair, r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
  let E34 := (S3 ×ˢ S4).filter (fun rs => Disjoint (zeroSet rs.1) (zeroSet rs.2))
  let E23 := (S2 ×ˢ S3).filter (fun rs => Disjoint (zeroSet rs.1) (zeroSet rs.2))
  let E24 := (S2 ×ˢ S4).filter (fun rs => Disjoint (zeroSet rs.1) (zeroSet rs.2))
  let M24 := (S2 ×ˢ S4).filter (fun rs => (zeroSet rs.1 ∩ zeroSet rs.2).card = 1)
  let E01 := (S01 ×ˢ (S3 ∪ S4)).filter (fun rs => Disjoint (zeroSet rs.1) (zeroSet rs.2))
  let T33 := (S2 ×ˢ S3.powersetCard 2).filter (fun tr =>
    ∃ l ∈ tr.2, ∃ u ∈ tr.2, l ≠ u ∧
      Disjoint (zeroSet l) (zeroSet tr.1) ∧ Disjoint (zeroSet u) (zeroSet tr.1) ∧
      Disjoint (zeroSet l) (zeroSet u))
  let T34 := (S2 ×ˢ (S3 ×ˢ S4)).filter (fun tr =>
    (zeroSet tr.2.2 ∩ zeroSet tr.1).card = 1 ∧
      zeroSet tr.2.1 = (zeroSet tr.1 ∪ zeroSet tr.2.2)ᶜ)
  let T44 := (S2 ×ˢ S4.powersetCard 2).filter (fun tr =>
    ∃ l ∈ tr.2, ∃ u ∈ tr.2, l ≠ u ∧
      (zeroSet l ∩ zeroSet tr.1).card = 1 ∧ (zeroSet u ∩ zeroSet tr.1).card = 1 ∧
      zeroSet u \ zeroSet tr.1 = (zeroSet tr.1 ∪ zeroSet l)ᶜ)
  -- Helper: three sets of card >= 3 in Fin 8 cannot be pairwise disjoint
  have hno_tri3 : ∀ x y z : Fin (2 * 4) → Bool,
      3 ≤ (zeroSet x).card → 3 ≤ (zeroSet y).card → 3 ≤ (zeroSet z).card →
      Disjoint (zeroSet x) (zeroSet y) → Disjoint (zeroSet y) (zeroSet z) →
      ¬ Disjoint (zeroSet x) (zeroSet z) := by
    intro x y z hx hy hz hxy hyz hxz
    have hd : Disjoint (zeroSet x ∪ zeroSet y) (zeroSet z) :=
      Finset.disjoint_union_left.mpr ⟨hxz, hyz⟩
    have hc : (zeroSet x ∪ zeroSet y ∪ zeroSet z).card ≤ 8 :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hxy] at hc
    omega
  -- Mantel on S3
  have hm3 : 4 * E33.card ≤ S3.card * S3.card := by
    apply mantel_triangle_free S3 (fun r s => r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
      (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.1 rfl)
    intro x hx y hy z hz hxy hyz hxz
    exact hno_tri3 x y z (Finset.mem_filter.mp hx).2.ge
      (Finset.mem_filter.mp hy).2.ge (Finset.mem_filter.mp hz).2.ge
      hxy.2 hyz.2 hxz.2
  -- Mantel on S3 ∪ S4
  have hS34_disj : Disjoint S3 S4 := Finset.disjoint_left.mpr fun r h1 h2 => by
    simp only [S3, S4, Finset.mem_filter] at h1 h2
    have := h1.2; have := h2.2; omega
  have hm34 : 4 * (E33.card + E34.card + E44.card) ≤ (S3.card + S4.card) * (S3.card + S4.card) := by
    let Eall := ((S3 ∪ S4).powersetCard 2).filter (fun pair =>
      ∃ r ∈ pair, ∃ s ∈ pair, r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
    have hmantel : 4 * Eall.card ≤ (S3 ∪ S4).card * (S3 ∪ S4).card := by
      apply mantel_triangle_free (S3 ∪ S4) (fun r s => r ≠ s ∧ Disjoint (zeroSet r) (zeroSet s))
        (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.1 rfl)
      intro x hx y hy z hz hxy hyz hxz
      have h3 : ∀ w ∈ S3 ∪ S4, 3 ≤ (zeroSet w).card := by
        intro w hw
        simp only [S3, S4, Finset.mem_union, Finset.mem_filter] at hw
        rcases hw with h | h <;> (have := h.2; omega)
      exact hno_tri3 x y z (h3 x hx) (h3 y hy) (h3 z hz) hxy.2 hyz.2 hxz.2
    let E34img := E34.image (fun rs => ({rs.1, rs.2} : Finset (Fin (2 * 4) → Bool)))
    have hE34img_card : E34img.card = E34.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hEq
      dsimp only at hEq
      have ha1 : a.1 ∈ S3 := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
      have ha2 : a.2 ∈ S4 := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2
      have hb1 : b.1 ∈ S3 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
      have hb2 : b.2 ∈ S4 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2
      have ha1m : a.1 ∈ ({b.1, b.2} : Finset (Fin (2 * 4) → Bool)) := by rw [← hEq]; simp
      have ha2m : a.2 ∈ ({b.1, b.2} : Finset (Fin (2 * 4) → Bool)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1m ha2m
      have h1 : a.1 = b.1 := ha1m.resolve_right (fun h => Finset.disjoint_left.mp hS34_disj ha1 (h ▸ hb2))
      have h2 : a.2 = b.2 := ha2m.resolve_left (fun h => Finset.disjoint_left.mp hS34_disj hb1 (h ▸ ha2))
      exact Prod.ext h1 h2
    have hdisj1 : Disjoint E33 E44 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have hx3 : x ∈ S3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1 (by simp)
      have hx4 : x ∈ S4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1 (by simp)
      exact Finset.disjoint_left.mp hS34_disj hx3 hx4
    have hdisj2 : Disjoint (E33 ∪ E44) E34img := by
      rw [Finset.disjoint_left]
      intro p h12 h3
      obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp h3
      have hr3 : rs.1 ∈ S3 := (Finset.mem_product.mp (Finset.mem_filter.mp hrs).1).1
      have hs4 : rs.2 ∈ S4 := (Finset.mem_product.mp (Finset.mem_filter.mp hrs).1).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hs3 : rs.2 ∈ S3 :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1 (by simp)
        exact Finset.disjoint_left.mp hS34_disj hs3 hs4
      · have hr4 : rs.1 ∈ S4 :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1 (by simp)
        exact Finset.disjoint_left.mp hS34_disj hr3 hr4
    have hsub : E33 ∪ E44 ∪ E34img ⊆ Eall := by
      intro p hp
      rcases Finset.mem_union.mp hp with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1.trans Finset.subset_union_left,
             (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2⟩,
            (Finset.mem_filter.mp h1).2⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1.trans Finset.subset_union_right,
             (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2⟩,
            (Finset.mem_filter.mp h2).2⟩
      · obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp h3
        have hr3 : rs.1 ∈ S3 := (Finset.mem_product.mp (Finset.mem_filter.mp hrs).1).1
        have hs4 : rs.2 ∈ S4 := (Finset.mem_product.mp (Finset.mem_filter.mp hrs).1).2
        have hne : rs.1 ≠ rs.2 := fun h => Finset.disjoint_left.mp hS34_disj hr3 (h ▸ hs4)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by simp [hne]⟩,
          rs.1, by simp, rs.2, by simp, hne, (Finset.mem_filter.mp hrs).2⟩
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_union_left _ hr3
        · exact Finset.mem_union_right _ hs4
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hE34img_card] at hle
    rw [Finset.card_union_of_disjoint hS34_disj] at hmantel
    omega
  -- Elementary edge-count bounds
  have he34 : E34.card ≤ S3.card * S4.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product S3 S4).le
  have he44 : E44.card ≤ S4.card * (S4.card - 1) / 2 := by
    calc
      E44.card ≤ (S4.powersetCard 2).card := Finset.card_filter_le _ _
      _ = Nat.choose S4.card 2 := Finset.card_powersetCard 2 S4
      _ = S4.card * (S4.card - 1) / 2 := Nat.choose_two_right S4.card
  have he22 : E22.card ≤ S2.card * (S2.card - 1) / 2 := by
    calc
      E22.card ≤ (S2.powersetCard 2).card := Finset.card_filter_le _ _
      _ = Nat.choose S2.card 2 := Finset.card_powersetCard 2 S2
      _ = S2.card * (S2.card - 1) / 2 := Nat.choose_two_right S2.card
  have he23 : E23.card ≤ S2.card * S3.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_product S2 S3).le
  have he01 : E01.card ≤ S01.card * (S3.card + S4.card) := by
    calc
      E01.card ≤ (S01 ×ˢ (S3 ∪ S4)).card := Finset.card_filter_le _ _
      _ = S01.card * (S3 ∪ S4).card := Finset.card_product _ _
      _ = S01.card * (S3.card + S4.card) := by rw [Finset.card_union_of_disjoint hS34_disj]
  have h24 : E24.card + M24.card ≤ S2.card * S4.card := by
    have hdisj : Disjoint E24 M24 := by
      rw [Finset.disjoint_left]
      intro rs h1 h2
      have hd : Disjoint (zeroSet rs.1) (zeroSet rs.2) := (Finset.mem_filter.mp h1).2
      have h1c : (zeroSet rs.1 ∩ zeroSet rs.2).card = 1 := (Finset.mem_filter.mp h2).2
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at h1c
      simp at h1c
    have hsub : E24 ∪ M24 ⊆ S2 ×ˢ S4 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product] at hle
    exact hle
  -- Triple cardinality bounds: T33 ≤ E33, T34 ≤ M24, T44 ≤ M24
  have hT33 : T33.card ≤ E33.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro tr htr
      have hmem := Finset.mem_filter.mp htr
      obtain ⟨l, hl, u, hu, hlu, _, _, hd⟩ := hmem.2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem.1).2, l, hl, u, hu, hlu, hd⟩
    · intro a ha b hb hEq
      rcases a with ⟨c1, p1⟩
      rcases b with ⟨c2, p2⟩
      dsimp only at hEq
      subst p2
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hc1 : (zeroSet c1).card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp ha'.1).1).2
      have hc2 : (zeroSet c2).card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hb'.1).1).2
      obtain ⟨l, hl, u, hu, hlu, hlc1, huc1, hlu_d⟩ := ha'.2
      have hsubp := (Finset.mem_powersetCard.mp (Finset.mem_product.mp ha'.1).2).1
      have hl3 : (zeroSet l).card = 3 := (Finset.mem_filter.mp (hsubp hl)).2
      have hu3 : (zeroSet u).card = 3 := (Finset.mem_filter.mp (hsubp hu)).2
      have hcompl_card : (zeroSet l ∪ zeroSet u)ᶜ.card = 2 := by
        rw [Finset.card_compl, Finset.card_union_of_disjoint hlu_d, hl3, hu3]
        simp only [Fintype.card_fin]
      have hc1_eq : zeroSet c1 = (zeroSet l ∪ zeroSet u)ᶜ := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rw [Finset.mem_compl, Finset.mem_union]
          rintro (hvl | hvu)
          · exact Finset.disjoint_left.mp hlc1 hvl hv
          · exact Finset.disjoint_left.mp huc1 hvu hv
        · omega
      obtain ⟨l', hl', u', hu', hl'u', hlc2, huc2, _⟩ := hb'.2
      have hpair : p1 = {l, u} := by
        have hsub : {l, u} ⊆ p1 := Finset.insert_subset_iff.mpr ⟨hl, Finset.singleton_subset_iff.mpr hu⟩
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [(Finset.mem_powersetCard.mp (Finset.mem_product.mp ha'.1).2).2]; simp [hlu])).symm
      have hlu_eq : (l' = l ∧ u' = u) ∨ (l' = u ∧ u' = l) := by
        rw [hpair] at hl' hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl' hu'
        rcases hl' with rfl | rfl <;> rcases hu' with rfl | rfl
        · exact False.elim (hl'u' rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hl'u' rfl)
      have hc2_eq : zeroSet c2 = (zeroSet l ∪ zeroSet u)ᶜ := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rw [Finset.mem_compl, Finset.mem_union]
          rintro (hvl | hvu)
          · rcases hlu_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.disjoint_left.mp hlc2 hvl hv
            · exact Finset.disjoint_left.mp huc2 hvl hv
          · rcases hlu_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.disjoint_left.mp huc2 hvu hv
            · exact Finset.disjoint_left.mp hlc2 hvu hv
        · omega
      exact Prod.ext (zeroSet_injective (hc1_eq.trans hc2_eq.symm)) rfl
  have hT34 : T34.card ≤ M24.card := by
    apply Finset.card_le_card_of_injOn (fun tr => (tr.1, tr.2.2))
    · intro tr htr
      have hmem := Finset.mem_filter.mp htr
      have hp1 := Finset.mem_product.mp hmem.1
      have hp2 := Finset.mem_product.mp hp1.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1.1, hp2.2⟩, ?_⟩
      rw [Finset.inter_comm]; exact hmem.2.1
    · intro a ha b hb hEq
      rcases a with ⟨c1, l1, u1⟩
      rcases b with ⟨c2, l2, u2⟩
      dsimp only at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hl1 := (Finset.mem_filter.mp ha).2.2
      have hl2 := (Finset.mem_filter.mp hb).2.2
      exact Prod.ext rfl (Prod.ext (zeroSet_injective (hl1.trans hl2.symm)) rfl)
  have hT44 : T44.card ≤ M24.card := by
    let T44o := (S2 ×ˢ (S4 ×ˢ S4)).filter (fun tr =>
      tr.2.1 ≠ tr.2.2 ∧
        (zeroSet tr.2.1 ∩ zeroSet tr.1).card = 1 ∧
        (zeroSet tr.2.2 ∩ zeroSet tr.1).card = 1 ∧
        zeroSet tr.2.2 \ zeroSet tr.1 = (zeroSet tr.1 ∪ zeroSet tr.2.1)ᶜ)
    have hlow : 2 * T44.card ≤ T44o.card := by
      let f : (Fin (2 * 4) → Bool) × ((Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool)) →
          (Fin (2 * 4) → Bool) × Finset (Fin (2 * 4) → Bool) := fun tr => (tr.1, {tr.2.1, tr.2.2})
      have hmaps : (T44o : Set _).MapsTo f T44 := by
        intro tr htr
        rcases tr with ⟨c, l, u⟩
        have hm := Finset.mem_filter.mp htr
        have hp1 := Finset.mem_product.mp hm.1
        have hp2 := Finset.mem_product.mp hp1.2
        dsimp only at hm hp1 hp2
        dsimp only [f]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hp1.1, Finset.mem_powersetCard.mpr ⟨?_, by simp [hm.2.1]⟩⟩,
          l, by simp, u, by simp, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hp2.1
        · exact hp2.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hge : ∀ x ∈ T44, 2 ≤ (T44o.filter (fun tr => f tr = x)).card := by
        intro x hx
        rcases x with ⟨c, pair⟩
        have hm := Finset.mem_filter.mp hx
        have hc2 : (zeroSet c).card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hm.1).1).2
        obtain ⟨l, hl, u, hu, hlu, hlc, huc, hu_eq⟩ := hm.2
        have hsubp := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).1
        have hlS4 : l ∈ S4 := hsubp hl
        have huS4 : u ∈ S4 := hsubp hu
        have hl4 : (zeroSet l).card = 4 := (Finset.mem_filter.mp hlS4).2
        have hu4 : (zeroSet u).card = 4 := (Finset.mem_filter.mp huS4).2
        have hpair : pair = {l, u} := by
          have hsub : {l, u} ⊆ pair := Finset.insert_subset_iff.mpr ⟨hl, Finset.singleton_subset_iff.mpr hu⟩
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [(Finset.mem_powersetCard.mp (Finset.mem_product.mp hm.1).2).2]; simp [hlu])).symm
        have hl_eq : zeroSet l \ zeroSet c = (zeroSet c ∪ zeroSet u)ᶜ := by
          ext v
          have hv_iff : v ∈ zeroSet u \ zeroSet c ↔ v ∈ (zeroSet c ∪ zeroSet l)ᶜ := by rw [hu_eq]
          simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, not_or] at hv_iff ⊢
          constructor
          · rintro ⟨hl, hnc⟩
            exact ⟨hnc, fun hu => (hv_iff.mp ⟨hu, hnc⟩).2 hl⟩
          · rintro ⟨hnc, hnu⟩
            exact ⟨Classical.byContradiction fun hnl => hnu (hv_iff.mpr ⟨hnc, hnl⟩).1, hnc⟩
        have h1 : (c, (l, u)) ∈ T44o.filter (fun tr => f tr = (c, pair)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp hm.1).1, Finset.mem_product.mpr ⟨hlS4, huS4⟩⟩,
            hlu, hlc, huc, hu_eq⟩, by simp [f, hpair]⟩
        have h2 : (c, (u, l)) ∈ T44o.filter (fun tr => f tr = (c, pair)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp hm.1).1, Finset.mem_product.mpr ⟨huS4, hlS4⟩⟩,
            hlu.symm, huc, hlc, hl_eq⟩, by dsimp only [f]; rw [hpair]; congr 1; ext w; simp [or_comm]⟩
        have hne : (c, (l, u)) ≠ (c, (u, l)) := fun h => hlu (Prod.mk.inj (Prod.mk.inj h).2).1
        have hsub2 : ({(c, (l, u)), (c, (u, l))} : Finset _) ⊆ T44o.filter (fun tr => f tr = (c, pair)) :=
          Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
        exact (by simp [hne] : 2 ≤ ({(c, (l, u)), (c, (u, l))} : Finset _).card).trans
          (Finset.card_le_card hsub2)
      calc
        2 * T44.card = ∑ _x ∈ T44, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ T44, (T44o.filter (fun tr => f tr = x)).card := Finset.sum_le_sum hge
    have hhigh : T44o.card ≤ 2 * M24.card := by
      let g : (Fin (2 * 4) → Bool) × ((Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool)) →
          (Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool) := fun tr => (tr.1, tr.2.1)
      have hmaps : (T44o : Set _).MapsTo g M24 := by
        intro tr htr
        have hm := Finset.mem_filter.mp htr
        have hp1 := Finset.mem_product.mp hm.1
        have hp2 := Finset.mem_product.mp hp1.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1.1, hp2.1⟩, ?_⟩
        rw [Finset.inter_comm]; exact hm.2.2.1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hle : ∀ x ∈ M24, (T44o.filter (fun tr => g tr = x)).card ≤ 2 := by
        intro x hx
        rcases x with ⟨c, l⟩
        have hc2 : (zeroSet c).card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).2
        let fib := T44o.filter (fun tr => g tr = (c, l))
        let pick : (Fin (2 * 4) → Bool) × ((Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool)) → Fin (2 * 4) := fun tr =>
          if h : (zeroSet tr.2.2 ∩ zeroSet tr.1).Nonempty then Classical.choose h else 0
        have hpick_maps : (fib : Set _).MapsTo pick (zeroSet c) := by
          intro tr htr
          have htr1 := Finset.mem_filter.mp (Finset.mem_filter.mp htr).1
          have hgeq : g tr = (c, l) := (Finset.mem_filter.mp htr).2
          have hcEq : tr.1 = c := congrArg Prod.fst hgeq
          have hne : (zeroSet tr.2.2 ∩ zeroSet tr.1).Nonempty :=
            Finset.card_pos.mp (by rw [htr1.2.2.2.1]; decide)
          simp only [Finset.mem_coe, pick, dif_pos hne]
          rw [← hcEq]
          exact (Finset.mem_inter.mp (Classical.choose_spec hne)).2
        have hpick_inj : (fib : Set _).InjOn pick := by
          intro a ha b hb hEq
          have ha1 := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
          have hb1 := Finset.mem_filter.mp (Finset.mem_filter.mp hb).1
          have hga : g a = (c, l) := (Finset.mem_filter.mp ha).2
          have hgb : g b = (c, l) := (Finset.mem_filter.mp hb).2
          rcases a with ⟨c1, l1, u1⟩
          rcases b with ⟨c2, l2, u2⟩
          dsimp only [g] at hga hgb
          obtain ⟨hc1, hl1⟩ := Prod.mk.inj hga
          obtain ⟨hc2, hl2⟩ := Prod.mk.inj hgb
          subst c1; subst l1; subst c2; subst l2
          have hne1 : (zeroSet u1 ∩ zeroSet c).Nonempty :=
            Finset.card_pos.mp (by rw [ha1.2.2.2.1]; decide)
          have hne2 : (zeroSet u2 ∩ zeroSet c).Nonempty :=
            Finset.card_pos.mp (by rw [hb1.2.2.2.1]; decide)
          simp only [pick, dif_pos hne1, dif_pos hne2] at hEq
          have hsing1 : zeroSet u1 ∩ zeroSet c = {Classical.choose hne1} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.singleton_subset_iff.mpr (Classical.choose_spec hne1))
              (by rw [ha1.2.2.2.1]; simp)).symm
          have hsing2 : zeroSet u2 ∩ zeroSet c = {Classical.choose hne2} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.singleton_subset_iff.mpr (Classical.choose_spec hne2))
              (by rw [hb1.2.2.2.1]; simp)).symm
          have hu_eq : zeroSet u1 = zeroSet u2 := by
            rw [← Finset.sdiff_union_inter (zeroSet u1) (zeroSet c),
              ← Finset.sdiff_union_inter (zeroSet u2) (zeroSet c),
              ha1.2.2.2.2, hb1.2.2.2.2, hsing1, hsing2, hEq]
          exact Prod.ext rfl (Prod.ext rfl (zeroSet_injective hu_eq))
        exact (Finset.card_le_card_of_injOn pick hpick_maps hpick_inj).trans hc2.le
      calc
        ∑ x ∈ M24, (T44o.filter (fun tr => g tr = x)).card
          ≤ ∑ _x ∈ M24, 2 := Finset.sum_le_sum hle
        _ = 2 * M24.card := by simp [Nat.mul_comm]
    omega
  -- Lemma A: if E33.card ≥ 1 and S2.card ≥ 1, then E23.card + (S2.card - 1) ≤ S2.card * S3.card
  have hA : 1 ≤ E33.card → 1 ≤ S2.card → E23.card + (S2.card - 1) ≤ S2.card * S3.card := by
    intro he33_pos _
    obtain ⟨pair, hpair⟩ := Finset.card_pos.mp (by omega : 0 < E33.card)
    have hpm := Finset.mem_filter.mp hpair
    obtain ⟨l, hl, u, hu, hlu, hlu_d⟩ := hpm.2
    have hsubp := (Finset.mem_powersetCard.mp hpm.1).1
    have hlS3 : l ∈ S3 := hsubp hl
    have huS3 : u ∈ S3 := hsubp hu
    have hl3 : (zeroSet l).card = 3 := (Finset.mem_filter.mp hlS3).2
    have hu3 : (zeroSet u).card = 3 := (Finset.mem_filter.mp huS3).2
    let good := S2.filter (fun c => Disjoint (zeroSet c) (zeroSet l) ∧ Disjoint (zeroSet c) (zeroSet u))
    have hgood_le : good.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c1 hc1 c2 hc2
      have hc1m := Finset.mem_filter.mp hc1
      have hc2m := Finset.mem_filter.mp hc2
      have hc1_2 : (zeroSet c1).card = 2 := (Finset.mem_filter.mp hc1m.1).2
      have hc2_2 : (zeroSet c2).card = 2 := (Finset.mem_filter.mp hc2m.1).2
      have hcc : (zeroSet l ∪ zeroSet u)ᶜ.card = 2 := by
        rw [Finset.card_compl, Finset.card_union_of_disjoint hlu_d, hl3, hu3]
        simp only [Fintype.card_fin]
      have heq1 : zeroSet c1 = (zeroSet l ∪ zeroSet u)ᶜ := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rw [Finset.mem_compl, Finset.mem_union]
          rintro (hvl | hvu)
          · exact Finset.disjoint_left.mp hc1m.2.1 hv hvl
          · exact Finset.disjoint_left.mp hc1m.2.2 hv hvu
        · omega
      have heq2 : zeroSet c2 = (zeroSet l ∪ zeroSet u)ᶜ := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          rw [Finset.mem_compl, Finset.mem_union]
          rintro (hvl | hvu)
          · exact Finset.disjoint_left.mp hc2m.2.1 hv hvl
          · exact Finset.disjoint_left.mp hc2m.2.2 hv hvu
        · omega
      exact zeroSet_injective (heq1.trans heq2.symm)
    let miss : (Fin (2 * 4) → Bool) → (Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool) := fun c =>
      if Disjoint (zeroSet c) (zeroSet l) then (c, u) else (c, l)
    have hmaps : ((S2 \ good : Finset _) : Set _).MapsTo miss (((S2 ×ˢ S3) \ E23 : Finset _) : Set _) := by
      intro c hc
      have hcs := Finset.mem_sdiff.mp hc
      have hnotgood : ¬ (Disjoint (zeroSet c) (zeroSet l) ∧ Disjoint (zeroSet c) (zeroSet u)) := by
        intro h; exact hcs.2 (Finset.mem_filter.mpr ⟨hcs.1, h⟩)
      by_cases hcl : Disjoint (zeroSet c) (zeroSet l)
      · have hcu : ¬ Disjoint (zeroSet c) (zeroSet u) := fun h => hnotgood ⟨hcl, h⟩
        simp only [Finset.mem_coe, miss, if_pos hcl, Finset.mem_sdiff, E23, Finset.mem_filter,
          Finset.mem_product, not_and]
        exact ⟨⟨hcs.1, huS3⟩, fun _ => hcu⟩
      · simp only [Finset.mem_coe, miss, if_neg hcl, Finset.mem_sdiff, E23, Finset.mem_filter,
          Finset.mem_product, not_and]
        exact ⟨⟨hcs.1, hlS3⟩, fun _ => hcl⟩
    have hinj : ((S2 \ good : Finset _) : Set _).InjOn miss := by
      intro c1 _ c2 _ hEq
      have hf := congrArg Prod.fst hEq
      by_cases h1 : Disjoint (zeroSet c1) (zeroSet l) <;>
        by_cases h2 : Disjoint (zeroSet c2) (zeroSet l) <;>
        simp [miss, h1, h2] at hf <;> exact hf
    have hcard_le := Finset.card_le_card_of_injOn miss hmaps hinj
    have hs1 : (S2 \ good).card = S2.card - good.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hs2 : ((S2 ×ˢ S3) \ E23).card = S2.card * S3.card - E23.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_product]
    omega
  -- Lemma B: dichotomy on S2 × S3
  have hB : 2 * E33.card ≤ S3.card ∨ (1 ≤ S3.card → E23.card + S2.card ≤ S2.card * S3.card) := by
    by_cases hall : ∃ c ∈ S2, ∀ l ∈ S3, Disjoint (zeroSet c) (zeroSet l)
    · left
      obtain ⟨c, hcS2, hallc⟩ := hall
      have hc2 : (zeroSet c).card = 2 := (Finset.mem_filter.mp hcS2).2
      let E33o := (S3 ×ˢ S3).filter (fun rs => rs.1 ≠ rs.2 ∧ Disjoint (zeroSet rs.1) (zeroSet rs.2))
      have hlow : 2 * E33.card ≤ E33o.card := by
        let f : (Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool) → Finset (Fin (2 * 4) → Bool) := fun rs => {rs.1, rs.2}
        have hmaps : (E33o : Set _).MapsTo f E33 := by
          intro rs hrs
          have hm := Finset.mem_filter.mp hrs
          have hp := Finset.mem_product.mp hm.1
          dsimp only [f]
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by simp [hm.2.1]⟩,
            rs.1, by simp, rs.2, by simp, hm.2.1, hm.2.2⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> [exact hp.1; exact hp.2]
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        have hge : ∀ pair ∈ E33, 2 ≤ (E33o.filter (fun rs => f rs = pair)).card := by
          intro pair hpair
          have hm := Finset.mem_filter.mp hpair
          obtain ⟨l, hl, u, hu, hlu, hd⟩ := hm.2
          have hsubp := (Finset.mem_powersetCard.mp hm.1).1
          have hpairEq : pair = {l, u} := by
            have hsub : {l, u} ⊆ pair := Finset.insert_subset_iff.mpr ⟨hl, Finset.singleton_subset_iff.mpr hu⟩
            exact (Finset.eq_of_subset_of_card_le hsub
              (by rw [(Finset.mem_powersetCard.mp hm.1).2]; simp [hlu])).symm
          have h1 : (l, u) ∈ E33o.filter (fun rs => f rs = pair) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubp hl, hsubp hu⟩,
              hlu, hd⟩, by simp [f, hpairEq]⟩
          have h2 : (u, l) ∈ E33o.filter (fun rs => f rs = pair) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubp hu, hsubp hl⟩,
              hlu.symm, hd.symm⟩, by dsimp only [f]; rw [hpairEq]; ext w; simp [or_comm]⟩
          have hne : (l, u) ≠ (u, l) := fun h => hlu (Prod.mk.inj h).1
          have hsub2 : ({(l, u), (u, l)} : Finset _) ⊆ E33o.filter (fun rs => f rs = pair) :=
            Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
          exact (by simp [hne] : 2 ≤ ({(l, u), (u, l)} : Finset _).card).trans
            (Finset.card_le_card hsub2)
        calc
          2 * E33.card = ∑ _p ∈ E33, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ p ∈ E33, (E33o.filter (fun rs => f rs = p)).card := Finset.sum_le_sum hge
      have hhigh : E33o.card ≤ S3.card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro rs hrs; exact (Finset.mem_product.mp (Finset.mem_filter.mp hrs).1).1
        · intro a ha b hb hEq
          rcases a with ⟨l1, u1⟩
          rcases b with ⟨l2, u2⟩
          dsimp only at hEq
          subst l2
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          have hlS3 : l1 ∈ S3 := (Finset.mem_product.mp ha'.1).1
          have hu1S3 : u1 ∈ S3 := (Finset.mem_product.mp ha'.1).2
          have hu2S3 : u2 ∈ S3 := (Finset.mem_product.mp hb'.1).2
          have hl3 : (zeroSet l1).card = 3 := (Finset.mem_filter.mp hlS3).2
          have hu1_3 : (zeroSet u1).card = 3 := (Finset.mem_filter.mp hu1S3).2
          have hu2_3 : (zeroSet u2).card = 3 := (Finset.mem_filter.mp hu2S3).2
          have hcc : (zeroSet c ∪ zeroSet l1)ᶜ.card = 3 := by
            rw [Finset.card_compl, Finset.card_union_of_disjoint (hallc l1 hlS3), hc2, hl3]
            simp only [Fintype.card_fin]
          have heq1 : zeroSet u1 = (zeroSet c ∪ zeroSet l1)ᶜ := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (hvc | hvl)
              · exact Finset.disjoint_left.mp (hallc u1 hu1S3) hvc hv
              · exact Finset.disjoint_left.mp ha'.2.2 hvl hv
            · omega
          have heq2 : zeroSet u2 = (zeroSet c ∪ zeroSet l1)ᶜ := by
            apply Finset.eq_of_subset_of_card_le
            · intro v hv
              rw [Finset.mem_compl, Finset.mem_union]
              rintro (hvc | hvl)
              · exact Finset.disjoint_left.mp (hallc u2 hu2S3) hvc hv
              · exact Finset.disjoint_left.mp hb'.2.2 hvl hv
            · omega
          exact Prod.ext rfl (zeroSet_injective (heq1.trans heq2.symm))
      omega
    · right
      intro _
      have hall' : ∀ c ∈ S2, ∃ l ∈ S3, ¬ Disjoint (zeroSet c) (zeroSet l) := by
        intro c hc
        by_contra h
        exact hall ⟨c, hc, fun l hl => Classical.byContradiction fun hd => h ⟨l, hl, hd⟩⟩
      let witness : (Fin (2 * 4) → Bool) → (Fin (2 * 4) → Bool) × (Fin (2 * 4) → Bool) := fun c =>
        if h : c ∈ S2 then (c, Classical.choose (hall' c h)) else (c, c)
      have hmaps : (S2 : Set _).MapsTo witness (((S2 ×ˢ S3) \ E23 : Finset _) : Set _) := by
        intro c hc
        have hc' : c ∈ S2 := hc
        have hspec := Classical.choose_spec (hall' c hc')
        simp only [Finset.mem_coe, witness, dif_pos hc', Finset.mem_sdiff, E23, Finset.mem_filter,
          Finset.mem_product, not_and]
        exact ⟨⟨hc', hspec.1⟩, fun _ => hspec.2⟩
      have hinj : (S2 : Set _).InjOn witness := by
        intro c1 h1 c2 h2 hEq
        have h1' : c1 ∈ S2 := h1
        have h2' : c2 ∈ S2 := h2
        simp only [witness, dif_pos h1', dif_pos h2'] at hEq
        exact (Prod.mk.inj hEq).1
      have hle := Finset.card_le_card_of_injOn witness hmaps hinj
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_product] at hle
      change S2.card ≤ S2.card * S3.card - E23.card at hle
      have hle2 : E23.card ≤ S2.card * S3.card := by
        simpa [Finset.card_product] using Finset.card_le_card (Finset.filter_subset _ (S2 ×ˢ S3))
      omega
  -- Now take the union of all 10 bad families in Ω 4!
  let badPairOf : Finset (Fin (2 * 4) → Bool) → Finset (Ω 4) := fun pair =>
    Finset.univ.filter fun p => ∃ r ∈ pair, ∃ s ∈ pair, r ≠ s ∧ fixedDirectedPred r s p
  let badTrioOf : (Fin (2 * 4) → Bool) × Finset (Fin (2 * 4) → Bool) → Finset (Ω 4) := fun tr =>
    Finset.univ.filter fun p => ∃ l ∈ tr.2, ∃ u ∈ tr.2, l ≠ u ∧ tripleDirectedPred l tr.1 u p
  let U1 := E33.biUnion badPairOf
  let U2 := E44.biUnion badPairOf
  let U3 := E22.biUnion badPairOf
  let U4 := E34.biUnion (fun rs => fixedEvent 4 rs.1 rs.2)
  let U5 := E23.biUnion (fun rs => fixedEvent 4 rs.1 rs.2)
  let U6 := E24.biUnion (fun rs => fixedEvent 4 rs.1 rs.2)
  let U7 := E01.biUnion (fun rs => fixedEvent 4 rs.1 rs.2)
  let U8 := T33.biUnion badTrioOf
  let U9 := T34.biUnion (fun tr => tripleEvent 4 tr.2.1 tr.1 tr.2.2)
  let U10 := T44.biUnion badTrioOf
  let badAll := U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 ∪ U7 ∪ U8 ∪ U9 ∪ U10
  have hbp_le : ∀ (pair : Finset (Fin (2 * 4) → Bool)) (r s : Fin (2 * 4) → Bool),
      pair = {r, s} → (badPairOf pair).card ≤ (fixedEvent 4 r s).card := by
    intro pair r s hEq
    subst pair
    apply Finset.card_le_card
    intro p hp
    simp only [badPairOf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨a, ha, b, hb, hab, hfix⟩ := hp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Finset.mem_union_left _ (mem_fixedDirected.mpr hfix)
    · exact Finset.mem_union_right _ (mem_fixedDirected.mpr hfix)
    · exact False.elim (hab rfl)
  have hbt_le : ∀ (c : Fin (2 * 4) → Bool) (pair : Finset (Fin (2 * 4) → Bool)) (l u : Fin (2 * 4) → Bool),
      pair = {l, u} → (badTrioOf (c, pair)).card ≤ 576 := by
    intro c pair l u hEq
    subst pair
    have hsub : badTrioOf (c, {l, u}) ⊆ tripleEvent 4 l c u := by
      intro p hp
      simp only [badTrioOf, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hp
      obtain ⟨a, ha, b, hb, hab, htr⟩ := hp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact Finset.mem_union_left _ (mem_tripleDirected.mpr htr)
      · exact Finset.mem_union_right _ (mem_tripleDirected.mpr htr)
      · exact False.elim (hab rfl)
    exact (Finset.card_le_card hsub).trans ((tripleEvent_card_le 4 l c u).trans (by decide))
  have hU1 : U1.card ≤ 1728 * E33.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ pair ∈ E33, (badPairOf pair).card ≤ ∑ _pair ∈ E33, 1728 := by
        apply Finset.sum_le_sum
        intro pair hp
        have hpm := Finset.mem_filter.mp hp
        obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpm.1).2
        have hfb := fixedEvent4_bound r s
        exact (hbp_le {r, s} r s rfl).trans (hfb.trans (by split_ifs <;> omega))
      _ = 1728 * E33.card := by simp [Nat.mul_comm]
  have hU2 : U2.card ≤ 1152 * E44.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ pair ∈ E44, (badPairOf pair).card ≤ ∑ _pair ∈ E44, 1152 := by
        apply Finset.sum_le_sum
        intro pair hp
        have hpm := Finset.mem_filter.mp hp
        obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpm.1).2
        have hsub := (Finset.mem_powersetCard.mp hpm.1).1
        have hrS : r ∈ S4 := hsub (by simp)
        have hsS : s ∈ S4 := hsub (by simp)
        have hr4 : (zeroSet r).card = 4 := (Finset.mem_filter.mp hrS).2
        have hs4 : (zeroSet s).card = 4 := (Finset.mem_filter.mp hsS).2
        have hfb := fixedEvent4_bound r s
        have hnot : ¬ (((zeroSet r).card = 3 ∧ (zeroSet s).card = 3) ∨
            ((zeroSet r).card = 3 ∧ (zeroSet s).card = 2) ∨
            ((zeroSet r).card = 2 ∧ (zeroSet s).card = 3)) := by omega
        simp only [if_neg hnot] at hfb
        exact (hbp_le {r, s} r s rfl).trans (hfb.trans (by split_ifs <;> omega))
      _ = 1152 * E44.card := by simp [Nat.mul_comm]
  have hU3 : U3.card ≤ 1152 * E22.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ pair ∈ E22, (badPairOf pair).card ≤ ∑ _pair ∈ E22, 1152 := by
        apply Finset.sum_le_sum
        intro pair hp
        have hpm := Finset.mem_filter.mp hp
        obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpm.1).2
        have hsub := (Finset.mem_powersetCard.mp hpm.1).1
        have hrS : r ∈ S2 := hsub (by simp)
        have hsS : s ∈ S2 := hsub (by simp)
        have hr2 : (zeroSet r).card = 2 := (Finset.mem_filter.mp hrS).2
        have hs2 : (zeroSet s).card = 2 := (Finset.mem_filter.mp hsS).2
        have hfb := fixedEvent4_bound r s
        have hnot : ¬ (((zeroSet r).card = 3 ∧ (zeroSet s).card = 3) ∨
            ((zeroSet r).card = 3 ∧ (zeroSet s).card = 2) ∨
            ((zeroSet r).card = 2 ∧ (zeroSet s).card = 3)) := by omega
        simp only [if_neg hnot] at hfb
        exact (hbp_le {r, s} r s rfl).trans (hfb.trans (by split_ifs <;> omega))
      _ = 1152 * E22.card := by simp [Nat.mul_comm]
  have hU4 : U4.card ≤ 1152 * E34.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ rs ∈ E34, (fixedEvent 4 rs.1 rs.2).card ≤ ∑ _rs ∈ E34, 1152 := by
        apply Finset.sum_le_sum
        intro rs hrs
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
        have hr3 : (zeroSet rs.1).card = 3 := (Finset.mem_filter.mp hp.1).2
        have hs4 : (zeroSet rs.2).card = 4 := (Finset.mem_filter.mp hp.2).2
        have hfb := fixedEvent4_bound rs.1 rs.2
        have hnot : ¬ (((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 3) ∨
            ((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 2) ∨
            ((zeroSet rs.1).card = 2 ∧ (zeroSet rs.2).card = 3)) := by omega
        simp only [if_neg hnot] at hfb
        exact hfb.trans (by split_ifs <;> omega)
      _ = 1152 * E34.card := by simp [Nat.mul_comm]
  have hU5 : U5.card ≤ 1728 * E23.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ rs ∈ E23, (fixedEvent 4 rs.1 rs.2).card ≤ ∑ _rs ∈ E23, 1728 := by
        apply Finset.sum_le_sum
        intro rs _
        have hfb := fixedEvent4_bound rs.1 rs.2
        exact hfb.trans (by split_ifs <;> omega)
      _ = 1728 * E23.card := by simp [Nat.mul_comm]
  have hU6 : U6.card ≤ 1152 * E24.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ rs ∈ E24, (fixedEvent 4 rs.1 rs.2).card ≤ ∑ _rs ∈ E24, 1152 := by
        apply Finset.sum_le_sum
        intro rs hrs
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
        have hr2 : (zeroSet rs.1).card = 2 := (Finset.mem_filter.mp hp.1).2
        have hs4 : (zeroSet rs.2).card = 4 := (Finset.mem_filter.mp hp.2).2
        have hfb := fixedEvent4_bound rs.1 rs.2
        have hnot : ¬ (((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 3) ∨
            ((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 2) ∨
            ((zeroSet rs.1).card = 2 ∧ (zeroSet rs.2).card = 3)) := by omega
        simp only [if_neg hnot] at hfb
        exact hfb.trans (by split_ifs <;> omega)
      _ = 1152 * E24.card := by simp [Nat.mul_comm]
  have hU7 : U7.card ≤ 1152 * E01.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ rs ∈ E01, (fixedEvent 4 rs.1 rs.2).card ≤ ∑ _rs ∈ E01, 1152 := by
        apply Finset.sum_le_sum
        intro rs hrs
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
        have hr01 : (zeroSet rs.1).card ≤ 1 := (Finset.mem_filter.mp hp.1).2
        have hfb := fixedEvent4_bound rs.1 rs.2
        have hnot : ¬ (((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 3) ∨
            ((zeroSet rs.1).card = 3 ∧ (zeroSet rs.2).card = 2) ∨
            ((zeroSet rs.1).card = 2 ∧ (zeroSet rs.2).card = 3)) := by omega
        simp only [if_neg hnot] at hfb
        exact hfb.trans (by split_ifs <;> omega)
      _ = 1152 * E01.card := by simp [Nat.mul_comm]
  have hU8 : U8.card ≤ 576 * T33.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ tr ∈ T33, (badTrioOf tr).card ≤ ∑ _tr ∈ T33, 576 := by
        apply Finset.sum_le_sum
        intro tr htr
        rcases tr with ⟨c, pair⟩
        obtain ⟨l, u, _, rfl⟩ := Finset.card_eq_two.mp
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp htr).1).2).2
        exact hbt_le c {l, u} l u rfl
      _ = 576 * T33.card := by simp [Nat.mul_comm]
  have hU9 : U9.card ≤ 576 * T34.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ tr ∈ T34, (tripleEvent 4 tr.2.1 tr.1 tr.2.2).card ≤ ∑ _tr ∈ T34, 576 := by
        apply Finset.sum_le_sum
        intro tr _
        exact (tripleEvent_card_le 4 tr.2.1 tr.1 tr.2.2).trans (by decide)
      _ = 576 * T34.card := by simp [Nat.mul_comm]
  have hU10 : U10.card ≤ 576 * T44.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ tr ∈ T44, (badTrioOf tr).card ≤ ∑ _tr ∈ T44, 576 := by
        apply Finset.sum_le_sum
        intro tr htr
        rcases tr with ⟨c, pair⟩
        obtain ⟨l, u, _, rfl⟩ := Finset.card_eq_two.mp
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp htr).1).2).2
        exact hbt_le c {l, u} l u rfl
      _ = 576 * T44.card := by simp [Nat.mul_comm]
  have hbad_le : badAll.card ≤
      U1.card + U2.card + U3.card + U4.card + U5.card +
      U6.card + U7.card + U8.card + U9.card + U10.card := by
    have c9 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 ∪ U7 ∪ U8 ∪ U9) U10
    have c8 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 ∪ U7 ∪ U8) U9
    have c7 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 ∪ U7) U8
    have c6 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6) U7
    have c5 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5) U6
    have c4 := Finset.card_union_le (U1 ∪ U2 ∪ U3 ∪ U4) U5
    have c3 := Finset.card_union_le (U1 ∪ U2 ∪ U3) U4
    have c2 := Finset.card_union_le (U1 ∪ U2) U3
    have c1 := Finset.card_union_le U1 U2
    dsimp only [badAll]
    omega
  have harith := four_arith_combine S01.card S2.card S3.card S4.card
    E33.card E34.card E44.card E23.card hS_sum hm3 hm34 he34 he44 he23 hA hB
  have hlt : badAll.card < (Finset.univ : Finset (Ω 4)).card := by
    rw [Finset.card_univ, card_omega]
    have h40320 : (2 * 4).factorial = 40320 := by decide
    rw [h40320]
    omega
  obtain ⟨p, _, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨p, (Ranks.feasible_iff_no_obstructions (by decide : 4 ≤ 4) _).mpr ⟨?_, ?_⟩⟩
  · intro a b ha hb hpot
    apply hp_not
    have hfix : fixedDirectedPred a.1 b.1 p := ⟨ha, hb, hpot⟩
    have hst := fixedDirected_structural hfix
    have hd : Disjoint (zeroSet a.1) (zeroSet b.1) := hst.1
    have hD0 : (colD a.1 b.1).card = 0 := by rw [(colD_eq_empty_iff a.1 b.1).mpr hd]; rfl
    have hB_c : (colB a.1 b.1).card = (zeroSet b.1).card := colB_card_of_disjoint hd
    have hC_c : (colC a.1 b.1).card = (zeroSet a.1).card := colC_card_of_disjoint hd
    have hsum : (colA a.1 b.1).card + (zeroSet b.1).card + (zeroSet a.1).card = 8 := by
      have := col_card_sum a.1 b.1; omega
    have hA_le : (colA a.1 b.1).card ≤ 4 := hst.2.1
    have hB_le : (colB a.1 b.1).card ≤ 4 := hst.2.2.1
    have hC_le : (colC a.1 b.1).card ≤ 4 := hst.2.2.2.1
    have ha_le : (zeroSet a.1).card ≤ 4 := by omega
    have hb_le : (zeroSet b.1).card ≤ 4 := by omega
    have hab_ge : 4 ≤ (zeroSet a.1).card + (zeroSet b.1).card := by omega
    have hab_ne : a.1 ≠ b.1 := by
      intro he
      have h0 := (Ranks.fixed_fixed_comparison ha hb false false).mpr hpot ⟨0, by decide⟩
      simp [he] at h0
    have ha_mem : a.1 ∈ S := a.2
    have hb_mem : b.1 ∈ S := b.2
    have hfe_ab : p ∈ fixedEvent 4 a.1 b.1 := Finset.mem_union_left _ (mem_fixedDirected.mpr hfix)
    have hfe_ba : p ∈ fixedEvent 4 b.1 a.1 := Finset.mem_union_right _ (mem_fixedDirected.mpr hfix)
    have hpair_mem : p ∈ badPairOf {a.1, b.1} :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, a.1, by simp, b.1, by simp, hab_ne, hfix⟩
    -- Dispatch on (|Z(a)|, |Z(b)|)
    by_cases h1 : (zeroSet a.1).card = 3 ∧ (zeroSet b.1).card = 3
    · have hp1 : p ∈ U1 := Finset.mem_biUnion.mpr ⟨{a.1, b.1},
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha_mem, h1.1⟩
          · exact Finset.mem_filter.mpr ⟨hb_mem, h1.2⟩, by simp [hab_ne]⟩,
          a.1, by simp, b.1, by simp, hab_ne, hd⟩, hpair_mem⟩
      simp [badAll, hp1]
    by_cases h2 : (zeroSet a.1).card = 4 ∧ (zeroSet b.1).card = 4
    · have hp2 : p ∈ U2 := Finset.mem_biUnion.mpr ⟨{a.1, b.1},
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha_mem, h2.1⟩
          · exact Finset.mem_filter.mpr ⟨hb_mem, h2.2⟩, by simp [hab_ne]⟩,
          a.1, by simp, b.1, by simp, hab_ne, hd⟩, hpair_mem⟩
      simp [badAll, hp2]
    by_cases h3 : (zeroSet a.1).card = 2 ∧ (zeroSet b.1).card = 2
    · have hp3 : p ∈ U3 := Finset.mem_biUnion.mpr ⟨{a.1, b.1},
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha_mem, h3.1⟩
          · exact Finset.mem_filter.mpr ⟨hb_mem, h3.2⟩, by simp [hab_ne]⟩,
          a.1, by simp, b.1, by simp, hab_ne, hd⟩, hpair_mem⟩
      simp [badAll, hp3]
    by_cases h4a : (zeroSet a.1).card = 3 ∧ (zeroSet b.1).card = 4
    · have hp4 : p ∈ U4 := Finset.mem_biUnion.mpr ⟨(a.1, b.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha_mem, h4a.1⟩, Finset.mem_filter.mpr ⟨hb_mem, h4a.2⟩⟩, hd⟩,
        hfe_ab⟩
      simp [badAll, hp4]
    by_cases h4b : (zeroSet a.1).card = 4 ∧ (zeroSet b.1).card = 3
    · have hp4 : p ∈ U4 := Finset.mem_biUnion.mpr ⟨(b.1, a.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hb_mem, h4b.2⟩, Finset.mem_filter.mpr ⟨ha_mem, h4b.1⟩⟩, hd.symm⟩,
        hfe_ba⟩
      simp [badAll, hp4]
    by_cases h5a : (zeroSet a.1).card = 2 ∧ (zeroSet b.1).card = 3
    · have hp5 : p ∈ U5 := Finset.mem_biUnion.mpr ⟨(a.1, b.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha_mem, h5a.1⟩, Finset.mem_filter.mpr ⟨hb_mem, h5a.2⟩⟩, hd⟩,
        hfe_ab⟩
      simp [badAll, hp5]
    by_cases h5b : (zeroSet a.1).card = 3 ∧ (zeroSet b.1).card = 2
    · have hp5 : p ∈ U5 := Finset.mem_biUnion.mpr ⟨(b.1, a.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hb_mem, h5b.2⟩, Finset.mem_filter.mpr ⟨ha_mem, h5b.1⟩⟩, hd.symm⟩,
        hfe_ba⟩
      simp [badAll, hp5]
    by_cases h6a : (zeroSet a.1).card = 2 ∧ (zeroSet b.1).card = 4
    · have hp6 : p ∈ U6 := Finset.mem_biUnion.mpr ⟨(a.1, b.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha_mem, h6a.1⟩, Finset.mem_filter.mpr ⟨hb_mem, h6a.2⟩⟩, hd⟩,
        hfe_ab⟩
      simp [badAll, hp6]
    by_cases h6b : (zeroSet a.1).card = 4 ∧ (zeroSet b.1).card = 2
    · have hp6 : p ∈ U6 := Finset.mem_biUnion.mpr ⟨(b.1, a.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hb_mem, h6b.2⟩, Finset.mem_filter.mpr ⟨ha_mem, h6b.1⟩⟩, hd.symm⟩,
        hfe_ba⟩
      simp [badAll, hp6]
    by_cases h7a : (zeroSet a.1).card ≤ 1
    · have hb34 : b.1 ∈ S3 ∪ S4 := by
        have : (zeroSet b.1).card = 3 ∨ (zeroSet b.1).card = 4 := by omega
        rcases this with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb_mem, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb_mem, h⟩)
      have hp7 : p ∈ U7 := Finset.mem_biUnion.mpr ⟨(a.1, b.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha_mem, h7a⟩, hb34⟩, hd⟩, hfe_ab⟩
      simp [badAll, hp7]
    · have hb01 : (zeroSet b.1).card ≤ 1 := by
        by_contra hgt
        have hza : (zeroSet a.1).card = 2 ∨ (zeroSet a.1).card = 3 ∨ (zeroSet a.1).card = 4 := by
          omega
        have hzb : (zeroSet b.1).card = 2 ∨ (zeroSet b.1).card = 3 ∨ (zeroSet b.1).card = 4 := by
          omega
        rcases hza with ha' | ha' | ha' <;> rcases hzb with hb' | hb' | hb'
        · exact h3 ⟨ha', hb'⟩
        · exact h5a ⟨ha', hb'⟩
        · exact h6a ⟨ha', hb'⟩
        · exact h5b ⟨ha', hb'⟩
        · exact h1 ⟨ha', hb'⟩
        · exact h4a ⟨ha', hb'⟩
        · exact h6b ⟨ha', hb'⟩
        · exact h4b ⟨ha', hb'⟩
        · exact h2 ⟨ha', hb'⟩
      have ha34 : a.1 ∈ S3 ∪ S4 := by
        have : (zeroSet a.1).card = 3 ∨ (zeroSet a.1).card = 4 := by omega
        rcases this with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_mem, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha_mem, h⟩)
      have hp7 : p ∈ U7 := Finset.mem_biUnion.mpr ⟨(b.1, a.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hb_mem, hb01⟩, ha34⟩, hd.symm⟩, hfe_ba⟩
      simp [badAll, hp7]
  · rintro ⟨c, ⟨hc, u, hu, hcu⟩, ⟨_, l, hl, hlc⟩⟩
    apply hp_not
    have htrp : tripleDirectedPred l.1 c.1 u.1 p := ⟨hl, hc, hu, hlc, hcu⟩
    obtain ⟨_, _, _, _, _, _, hcC, hcSL, hcSU, hsdiffL, hsdiffU, hinterL, hinterU, hcardL, hcardU⟩ :=
      tripleDirected_structural htrp
    have hlu_ne : l.1 ≠ u.1 := by
      intro he
      have hpos : 0 < (tripleSL l.1 c.1 u.1).card := by rw [hcSL]; decide
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      simp only [tripleSL, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [he] at hv; simp [hv.2.1] at hv
    have hcS2 : c.1 ∈ S2 := Finset.mem_filter.mpr ⟨c.2, hcC⟩
    -- Note tripleSL and tripleSU are disjoint from zeroSet c and from each other, and partition (zeroSet c)ᶜ!
    have hSL_SU_disj : Disjoint (tripleSL l.1 c.1 u.1) (tripleSU l.1 c.1 u.1) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [tripleSL, tripleSU, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h1.2.1] at h2
    have hC_SL_disj : Disjoint (zeroSet c.1) (tripleSL l.1 c.1 u.1) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [zeroSet, tripleSL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h1] at h2
    have hC_SU_disj : Disjoint (zeroSet c.1) (tripleSU l.1 c.1 u.1) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [zeroSet, tripleSU, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h1] at h2
    have hSU_compl : tripleSU l.1 c.1 u.1 = (zeroSet c.1 ∪ tripleSL l.1 c.1 u.1)ᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hC_SU_disj h1 hv
        · exact Finset.disjoint_left.mp hSL_SU_disj h2 hv
      · rw [Finset.card_compl, Finset.card_union_of_disjoint hC_SL_disj, hcC, hcSL, hcSU, Fintype.card_fin]
    have hSL_compl : tripleSL l.1 c.1 u.1 = (zeroSet c.1 ∪ tripleSU l.1 c.1 u.1)ᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rw [Finset.mem_compl, Finset.mem_union]
        rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hC_SL_disj h1 hv
        · exact Finset.disjoint_left.mp hSL_SU_disj hv h2
      · rw [Finset.card_compl, Finset.card_union_of_disjoint hC_SU_disj, hcC, hcSL, hcSU, Fintype.card_fin]
    have hU_compl_eq : zeroSet c.1 ∪ zeroSet u.1 = zeroSet c.1 ∪ tripleSL l.1 c.1 u.1 := by
      rw [← hsdiffU, Finset.union_sdiff_self_eq_union]
    have hL_compl_eq : zeroSet c.1 ∪ zeroSet l.1 = zeroSet c.1 ∪ tripleSU l.1 c.1 u.1 := by
      rw [← hsdiffL, Finset.union_sdiff_self_eq_union]
    have hbt_mem : p ∈ badTrioOf (c.1, {l.1, u.1}) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, l.1, by simp, u.1, by simp, hlu_ne, htrp⟩
    rcases hcardL with hl3 | hl4 <;> rcases hcardU with hu3 | hu4
    · -- Both in S3 -> T33!
      have hl_inter0 : (zeroSet l.1 ∩ zeroSet c.1).card = 0 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet l.1) (zeroSet c.1)
        rw [hsdiffL, hcSU, hl3] at this; omega
      have hu_inter0 : (zeroSet u.1 ∩ zeroSet c.1).card = 0 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet u.1) (zeroSet c.1)
        rw [hsdiffU, hcSL, hu3] at this; omega
      have hlc_d : Disjoint (zeroSet l.1) (zeroSet c.1) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hl_inter0)
      have huc_d : Disjoint (zeroSet u.1) (zeroSet c.1) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hu_inter0)
      have hl_eq_SU : zeroSet l.1 = tripleSU l.1 c.1 u.1 := by
        rw [← hsdiffL, Finset.sdiff_eq_self_of_disjoint hlc_d]
      have hu_eq_SL : zeroSet u.1 = tripleSL l.1 c.1 u.1 := by
        rw [← hsdiffU, Finset.sdiff_eq_self_of_disjoint huc_d]
      have hlu_d : Disjoint (zeroSet l.1) (zeroSet u.1) := by
        rw [hl_eq_SU, hu_eq_SL]; exact hSL_SU_disj.symm
      have hp8 : p ∈ U8 := Finset.mem_biUnion.mpr ⟨(c.1, {l.1, u.1}),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcS2, Finset.mem_powersetCard.mpr ⟨by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨l.2, hl3⟩
          · exact Finset.mem_filter.mpr ⟨u.2, hu3⟩, by simp [hlu_ne]⟩⟩,
          l.1, by simp, u.1, by simp, hlu_ne, hlc_d, huc_d, hlu_d⟩, hbt_mem⟩
      simp [badAll, hp8]
    · -- l in S3, u in S4 -> T34!
      have hl_inter0 : (zeroSet l.1 ∩ zeroSet c.1).card = 0 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet l.1) (zeroSet c.1)
        rw [hsdiffL, hcSU, hl3] at this; omega
      have hu_inter1 : (zeroSet u.1 ∩ zeroSet c.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet u.1) (zeroSet c.1)
        rw [hsdiffU, hcSL, hu4] at this; omega
      have hlc_d : Disjoint (zeroSet l.1) (zeroSet c.1) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hl_inter0)
      have hl_eq : zeroSet l.1 = (zeroSet c.1 ∪ zeroSet u.1)ᶜ := by
        rw [hU_compl_eq, ← hSU_compl, ← hsdiffL, Finset.sdiff_eq_self_of_disjoint hlc_d]
      have hp9 : p ∈ U9 := Finset.mem_biUnion.mpr ⟨(c.1, (l.1, u.1)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcS2, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨l.2, hl3⟩, Finset.mem_filter.mpr ⟨u.2, hu4⟩⟩⟩,
          hu_inter1, hl_eq⟩,
        Finset.mem_union_left _ (mem_tripleDirected.mpr htrp)⟩
      simp [badAll, hp9]
    · -- l in S4, u in S3 -> T34 with (c, (u, l))!
      have hl_inter1 : (zeroSet l.1 ∩ zeroSet c.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet l.1) (zeroSet c.1)
        rw [hsdiffL, hcSU, hl4] at this; omega
      have hu_inter0 : (zeroSet u.1 ∩ zeroSet c.1).card = 0 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet u.1) (zeroSet c.1)
        rw [hsdiffU, hcSL, hu3] at this; omega
      have huc_d : Disjoint (zeroSet u.1) (zeroSet c.1) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hu_inter0)
      have hu_eq : zeroSet u.1 = (zeroSet c.1 ∪ zeroSet l.1)ᶜ := by
        rw [hL_compl_eq, ← hSL_compl, ← hsdiffU, Finset.sdiff_eq_self_of_disjoint huc_d]
      have hp9 : p ∈ U9 := Finset.mem_biUnion.mpr ⟨(c.1, (u.1, l.1)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcS2, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨u.2, hu3⟩, Finset.mem_filter.mpr ⟨l.2, hl4⟩⟩⟩,
          hl_inter1, hu_eq⟩,
        Finset.mem_union_right _ (mem_tripleDirected.mpr htrp)⟩
      simp [badAll, hp9]
    · -- Both in S4 -> T44!
      have hl_inter1 : (zeroSet l.1 ∩ zeroSet c.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet l.1) (zeroSet c.1)
        rw [hsdiffL, hcSU, hl4] at this; omega
      have hu_inter1 : (zeroSet u.1 ∩ zeroSet c.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (zeroSet u.1) (zeroSet c.1)
        rw [hsdiffU, hcSL, hu4] at this; omega
      have hu_sdiff : zeroSet u.1 \ zeroSet c.1 = (zeroSet c.1 ∪ zeroSet l.1)ᶜ := by
        rw [hsdiffU, hL_compl_eq, hSL_compl]
      have hp10 : p ∈ U10 := Finset.mem_biUnion.mpr ⟨(c.1, {l.1, u.1}),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcS2, Finset.mem_powersetCard.mpr ⟨by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨l.2, hl4⟩
          · exact Finset.mem_filter.mpr ⟨u.2, hu4⟩, by simp [hlu_ne]⟩⟩,
          l.1, by simp, u.1, by simp, hlu_ne, hl_inter1, hu_inter1, hu_sdiff⟩, hbt_mem⟩
      simp [badAll, hp10]

theorem matrix_representable4 (M : Fin 8 → Fin 8 → Bool) :
    Crown.KRepresentable (matrixGraph M) 4 := by
  classical
  let col : Fin 8 → (Fin (2 * 4) → Bool) := fun b a => M a b
  let S : Finset (Fin (2 * 4) → Bool) := Finset.univ.image col
  have hS : S.card ≤ 8 := Finset.card_image_le.trans (by simp)
  obtain ⟨p, r, hr, hn⟩ := exists_feasible_four_set S hS
  let lift : Fin 8 → S := fun b => ⟨col b, Finset.mem_image_of_mem col (Finset.mem_univ b)⟩
  have hp : Ranks.Feasible (fun b : Fin 8 => rowOf p (fun a => M a b)) :=
    ⟨fun b => r (lift b), fun b => hr (lift b), fun b c => hn (lift b) (lift c)⟩
  exact Crown.PairingWords.of_feasible (by decide) p M hp

end Crown.BalancedMid

/-!
# Balanced 6×6 bipartite case (`k = 3`) via `S₆`-symmetry lockstep certificate

Every 6×6 Boolean bipartite matrix has a 3-uniform word representation. The
proof reduces to a 1,102-node `S₆`-symmetry DAG stored in a balanced binary
tree (`k3Tree`, depth 12) together with the 759 minimal `p₀`-infeasibility
cores (51 small cores + 708 size-5/6 cores in a balanced BST `coresBigTree`,
depth 10). Stage 1 verifies by bounded kernel search that every `p₀`-infeasible
set of at most 6 rows contains one of the 759 cores; Stages 2–4 verify all
1,102 DAG nodes and deduce feasibility of every set of at most 6 rows by strong
induction down from root node 1101.
-/
namespace Crown.BalancedThree

open Crown.Ranks Crown.Orientations Crown.BalancedLarge

private inductive NatBST where
  | e
  | l (v : ℕ)
  | n (v : ℕ) (left right : NatBST)

private def NatBST.contains (x : ℕ) : NatBST → Bool
  | .e => false
  | .l v => x == v
  | .n v lt rt =>
    if x == v then true
    else if x < v then NatBST.contains x lt
    else NatBST.contains x rt

private inductive BinTree (α : Type) where
  | e
  | v (val : α)
  | b (left right : BinTree α)

private def BinTree.get {α : Type} (default : α) : BinTree α → ℕ → α
  | .e, _ => default
  | .v x, _ => x
  | .b l r, n =>
    if n % 2 == 0 then BinTree.get default l (n / 2)
    else BinTree.get default r (n / 2)

private inductive K3Node where
  | n6 (mustP : ℕ) (piTp : ℕ)
  | n5 (mustP : ℕ) (piT5 : ℕ) (fails : List ℕ)
  | n4 (mustP : ℕ) (pi : ℕ) (wits : List ℕ)

private def coresSmallPacked : List ℕ :=
([2817,2819,2825,2827,2882,2890,3077,3079,3142,3553,3554,3557,3558,3683,3687,3857,3859,3865,3867,3922,3930,4073,4074,4117,4119,4182]
    ++
    [4203,115521,162321,184161,222257,222261,222265,222521,222781,222785,229921,251761,252801,260477,260478,260479,260543,260608,260609,13901890,14164034,14750722,15295810,15799298,16082242])

private def coresBigTree : NatBST :=
  (.n 62181497704
  (.n 1103896576
  (.n 977835641
  (.n 938509406
  (.n 905600816
(.n 903348696 (.n 814082760 (.n 759741392 (.n 759736972 (.l 759736712) .e) (.n 795438222 (.l 777587597) .e)) (.n
    815185485 (.n 814091210 (.l 814086985) .e) (.n 903348695 (.l 851435985) .e))) (.n 904502315 (.n 903403816 (.n
    903403815 (.l 903348825) .e) (.n 903678441 (.l 903623321) .e)) (.n 904776941 (.n 904776940 (.l 904721950) .e) (.l
    905600815))))
(.n 920671521 (.n 920658651 (.n 905875441 (.n 905875440 (.l 905820450) .e) (.n 920658649 (.l 920658519) .e)) (.n
    920663071 (.n 920658781 (.l 920658779) .e) (.l 920671519))) (.n 922623274 (.n 922348779 (.n 920679971 (.l 920679969)
    .e) (.n 922348911 (.l 922348781) .e)) (.n 938509144 (.n 922623794 (.l 922623404) .e) (.l 938509404)))))
  (.n 941310515
(.n 939890972 (.n 939050075 (.n 938522144 (.n 938513629 (.l 938513369) .e) (.n 938522209 (.l 938522146) .e)) (.n
    939383915 (.n 939105066 (.l 939105065) .e) (.l 939890712))) (.n 940756905 (.n 940212015 (.n 940203565 (.l 939895392)
    .e) (.n 940474029 (.l 940440222) .e)) (.n 941302065 (.n 940773805 (.l 940756970) .e) (.l 941302066))))
(.n 958877676 (.n 957779176 (.n 957711576 (.n 957711572 (.l 941331505) .e) (.n 957779172 (.l 957745372) .e)) (.n
    958328426 (.n 958328422 (.l 958053797) .e) (.l 958810076))) (.n 959426926 (.n 959152301 (.n 959152297 (.l 959118497)
    .e) (.n 959426922 (.l 959393122) .e)) (.n 977831415 (.n 976457960 (.l 975621992) .e) (.l 977831416))))))
  (.n 1068757310
  (.n 1026955621
(.n 1013553790 (.n 978684476 (.n 978406920 (.n 978380666 (.l 978380665) .e) (.n 978667576 (.l 978667572) .e)) (.n
    996266385 (.n 996257805 (.l 996257545) .e) (.n 1013532665 (.l 1012159210) .e))) (.n 1026938461 (.n 1014108170 (.n
    1014081915 (.l 1013570690) .e) (.n 1026938453 (.l 1026938388) .e)) (.n 1026951388 (.n 1026938526 (.l 1026938518) .e)
    (.l 1026951396))))
(.n 1049745392 (.n 1030538153 (.n 1029439653 (.n 1026959846 (.l 1026959838) .e) (.n 1029440181 (.l 1029439661) .e)) (.n
    1049740712 (.n 1030538738 (.l 1030538608) .e) (.l 1049740972))) (.n 1067591597 (.n 1067350779 (.n 1065643485 (.l
    1063197597) .e) (.n 1067350911 (.l 1067350781) .e)) (.n 1068170617 (.n 1067625406 (.l 1067625404) .e) (.l
    1068208060)))))
  (.n 1100550372
(.n 1098340888 (.n 1085201404 (.n 1068986181 (.n 1068985661 (.l 1068985653) .e) (.n 1085201274 (.l 1081048222) .e)) (.n
    1085476029 (.n 1085442222 (.l 1085201794) .e) (.l 1086021242))) (.n 1098357853 (.n 1098341018 (.n 1098340961 (.l
    1098340953) .e) (.n 1098357788 (.l 1098341026) .e)) (.n 1099696985 (.n 1099692760 (.l 1098357918) .e) (.l
    1099701210))))
(.n 1101703797 (.n 1100858797 (.n 1100584172 (.n 1100576432 (.l 1100576172) .e) (.n 1100850797 (.l 1100584176) .e)) (.n
    1101133426 (.n 1101133422 (.l 1101125422) .e) (.l 1101699572))) (.n 1103347772 (.n 1101940653 (.n 1101893985 (.l
    1101708022) .e) (.n 1103334970 (.l 1103334905) .e)) (.n 1103368705 (.n 1103356222 (.l 1103348032) .e) (.l
    1103896572)))))))
  (.n 58809956740
  (.n 47026067733
  (.n 1140388608
(.n 1121472572 (.n 1105000397 (.n 1104090985 (.n 1104086760 (.l 1103897672) .e) (.n 1104996172 (.l 1104095210) .e)) (.n
    1105236153 (.n 1105189485 (.l 1105004622) .e) (.n 1118426992 (.l 1105236161) .e))) (.n 1123670672 (.n 1123095617 (.n
    1121497922 (.l 1121493697) .e) (.n 1123669572 (.l 1123370242) .e)) (.n 1140159810 (.n 1139610560 (.l 1137045985) .e)
    (.l 1140388153))))
(.n 43436693572 (.n 39938816205 (.n 1141486653 (.n 1141439985 (.l 1140388738) .e) (.n 39938816133 (.l 39938807683) .e))
    (.n 40010218633 (.n 40010210248 (.l 40010210183) .e) (.l 43418842947))) (.n 44706584983 (.n 43473768077 (.n
    43473767947 (.l 43436693704) .e) (.n 44705486483 (.l 43474042572) .e)) (.n 44759287572 (.n 44759012947 (.l
    44706585048) .e) (.l 44759287704)))))
  (.n 58574860248
(.n 54041612572 (.n 50615965805 (.n 50580264483 (.n 47027166233 (.l 47026067805) .e) (.n 50615965733 (.l 50581062947)
    .e)) (.n 54041337947 (.n 51741353704 (.l 51741353572) .e) (.l 54041338077))) (.n 55257128233 (.n 54169038572 (.n
    54151188077 (.l 54151187947) .e) (.n 55221427048 (.l 55221426983) .e)) (.n 58503466205 (.n 58503466133 (.l
    58503457683) .e) (.l 58574860183))))
(.n 58720720515 (.n 58720703607 (.n 58701474983 (.n 58700376483 (.l 58574868633) .e) (.n 58720699187 (.l 58701475048)
    .e)) (.n 58720716347 (.n 58720716087 (.l 58720703615) .e) (.l 58720720507))) (.n 58738571132 (.n 58738554232 (.n
    58738549812 (.l 58720720767) .e) (.n 58738566972 (.l 58738566712) .e)) (.n 58792106115 (.n 58792106107 (.l
    58738571392) .e) (.l 58809956732))))))
  (.n 60024090435
  (.n 59881285439
(.n 58881376140 (.n 58863525767 (.n 58863521347 (.n 58863508615 (.l 58863508607) .e) (.n 58863525515 (.l 58863525507)
    .e)) (.n 58881371972 (.n 58881359240 (.l 58881359232) .e) (.l 58881376132))) (.n 59881260089 (.n 59881251635 (.n
    59863421747 (.l 58881376392) .e) (.n 59881260085 (.l 59881251639) .e)) (.n 59881276985 (.n 59881268539 (.l
    59881268535) .e) (.l 59881285435))))
(.n 59988946885 (.n 59970842372 (.n 59952671035 (.n 59881293889 (.l 59881293885) .e) (.n 59952991747 (.l 59952679485)
    .e)) (.n 59988929985 (.n 59988921535 (.l 59970842504) .e) (.l 59988938435))) (.n 60007916877 (.n 60006226747 (.n
    59990028485 (.l 59990020035) .e) (.n 60007916747 (.l 60006226877) .e)) (.n 60024073539 (.n 60024073535 (.l
    60008191372) .e) (.l 60024081985)))))
  (.n 61256362645
(.n 61238752972 (.n 60026287435 (.n 60024098889 (.n 60024098885 (.l 60024090439) .e) (.n 60026278985 (.l 60026270535)
    .e)) (.n 61238740232 (.n 61238735812 (.l 60026295885) .e) (.l 61238752712))) (.n 61240937240 (.n 61239838732 (.n
    61238757392 (.l 61238757132) .e) (.n 61240937232 (.l 61239838740) .e)) (.n 61240954140 (.n 61240954132 (.l
    61240949972) .e) (.l 61240954392))))
(.n 61258560169 (.n 61258019105 (.n 61256363165 (.n 61256362905 (.l 61256362649) .e) (.n 61257461405 (.l 61256363169)
    .e)) (.n 61258559905 (.n 61258036005 (.l 61258019365) .e) (.l 61258560165))) (.n 62038417947 (.n 61983492947 (.n
    61258593965 (.l 61258593705) .e) (.n 62001343704 (.l 62001343572) .e)) (.n 62181222947 (.n 62038692572 (.l
    62038418077) .e) (.l 62181497572))))))))
  (.n 69377809485
  (.n 65934894947
  (.n 63594790357
  (.n 62346839045
(.n 62310863172 (.n 62310318145 (.n 62310313920 (.n 62310309760 (.l 62310309695) .e) (.n 62310313985 (.l 62310313922)
    .e)) (.n 62310588545 (.n 62310318210 (.l 62310318147) .e) (.n 62310863170 (.l 62310588547) .e))) (.n 62328984260 (.n
    62310867397 (.n 62310867395 (.l 62310863235) .e) (.n 62328984195 (.l 62310867460) .e)) (.n 62328992645 (.n
    62328988485 (.l 62328988420) .e) (.l 62328992710))))
(.n 63323662947 (.n 62364693897 (.n 62364689672 (.n 62364689670 (.l 62346839047) .e) (.n 62364693895 (.l 62364689735)
    .e)) (.n 63271234983 (.n 63270136483 (.l 62364693960) .e) (.l 63271235048))) (.n 63559089107 (.n 63555746483 (.n
    63323937704 (.l 63323937572) .e) (.n 63556845048 (.l 63556844983) .e)) (.n 63559363992 (.n 63559363732 (.l
    63559089367) .e) (.l 63576351747)))))
  (.n 64754489160
(.n 64736630085 (.n 63614313760 (.n 63609547572 (.n 63609272947 (.l 63594790617) .e) (.n 63614313695 (.l 63609547704)
    .e)) (.n 64736621635 (.n 63614601060 (.l 63614600995) .e) (.l 64736621639))) (.n 64736655439 (.n 64736638539 (.n
    64736638535 (.l 64736630089) .e) (.n 64736655435 (.l 64736646985) .e)) (.n 64754472260 (.n 64736663889 (.l
    64736663885) .e) (.l 64754472264))))
(.n 64775166245 (.n 64774608545 (.n 64754506064 (.n 64754506060 (.l 64754489164) .e) (.n 64774604322 (.l 64774604320)
    .e)) (.n 64774612772 (.n 64774612770 (.l 64774608547) .e) (.l 64774891620))) (.n 65591816233 (.n 64775440872 (.n
    64775440870 (.l 64775166247) .e) (.n 65590717805 (.l 65590717733) .e)) (.n 65877426233 (.n 65876327805 (.l
    65876327733) .e) (.l 65934894945))))))
  (.n 66932012492
  (.n 66895766217
(.n 66860042933 (.n 65935182310 (.n 65934903397 (.n 65934903395 (.l 65934895010) .e) (.n 65935182245 (.l 65934903460)
    .e)) (.n 65935731560 (.n 65935731497 (.l 65935731495) .e) (.l 66824341683))) (.n 66895753217 (.n 66895753088 (.n
    66895753087 (.l 66860043005) .e) (.n 66895753153 (.l 66895753152) .e)) (.n 66895757768 (.n 66895757767 (.l
    66895753218) .e) (.l 66895761992))))
(.n 66915272133 (.n 66913603777 (.n 66896302467 (.n 66896302402 (.l 66895766218) .e) (.n 66896315467 (.l 66896311242)
    .e)) (.n 66914161867 (.n 66914153027 (.l 66913612617) .e) (.l 66914722883))) (.n 66931463242 (.n 66931454403 (.n
    66931454402 (.l 66915272205) .e) (.n 66931454468 (.l 66931454467) .e)) (.n 66932003652 (.n 66931467468 (.l
    66931467467) .e) (.l 66932003717)))))
  (.n 68237051365
(.n 68201350107 (.n 67145652933 (.n 66986125448 (.n 66986125383 (.l 66932016717) .e) (.n 67109951683 (.l 66986674633)
    .e)) (.n 68200251615 (.n 68200251607 (.l 67145653005) .e) (.l 68200526232))) (.n 68202723232 (.n 68201624740 (.n
    68201624732 (.l 68201350115) .e) (.n 68202448615 (.l 68202448607) .e)) (.n 68235952865 (.n 68235952857 (.l
    68202723240) .e) (.l 68237051357))))
(.n 68323811992 (.n 68323803153 (.n 68323803087 (.n 68238149865 (.l 68238149857) .e) (.n 68323803152 (.l 68323803088)
    .e)) (.n 68323807767 (.n 68323803218 (.l 68323803217) .e) (.l 68323807768))) (.n 69180615805 (.n 69144914483 (.n
    68323816218 (.l 68323816217) .e) (.n 69180615733 (.l 69145712947) .e)) (.n 69360220483 (.n 69288518077 (.l
    69288517947) .e) (.l 69377801035)))))))
  (.n 71807176747
  (.n 70644384468
  (.n 69485762133
(.n 69435243747 (.n 69395651660 (.n 69380006485 (.n 69379998035 (.l 69378121747) .e) (.n 69380318877 (.l 69380318747)
    .e)) (.n 69430524483 (.n 69413746947 (.l 69397848660) .e) (.n 69434918483 (.l 69431322947) .e))) (.n 69484093777 (.n
    69466225805 (.n 69466225733 (.l 69435716947) .e) (.n 69470619805 (.l 69470619733) .e)) (.n 69484651867 (.n
    69484643027 (.l 69484102617) .e) (.l 69485212883))))
(.n 70574037572 (.n 70306003704 (.n 69490156133 (.n 69489606883 (.l 69485762205) .e) (.n 70306003572 (.l 69490156205)
    .e)) (.n 70538412504 (.n 70538412372 (.l 70448808572) .e) (.l 70540609372))) (.n 70596007572 (.n 70591613704 (.n
    70591613572 (.l 70574037704) .e) (.n 70595534504 (.l 70595534372) .e)) (.n 70644384403 (.n 70644384402 (.l
    70596007704) .e) (.l 70644384467)))))
  (.n 71754198695
(.n 71736542485 (.n 70644942492 (.n 70644397468 (.n 70644397467 (.l 70644393242) .e) (.n 70644933717 (.l 70644933652)
    .e)) (.n 71736538260 (.n 71736538195 (.l 70644946717) .e) (.l 71736542420))) (.n 71737091672 (.n 71736817045 (.n
    71736546710 (.l 71736546645) .e) (.n 71737091670 (.l 71736817047) .e)) (.n 71737095897 (.n 71737095895 (.l
    71737091735) .e) (.l 71737095960))))
(.n 71789908395 (.n 71772057770 (.n 71772049322 (.n 71772049320 (.l 71754198760) .e) (.n 71772053547 (.l 71772053545)
    .e)) (.n 71789899947 (.n 71789899945 (.l 71772057772) .e) (.l 71789900010))) (.n 71806893737 (.n 71806893607 (.n
    71789908460 (.l 71789908397) .e) (.n 71806893672 (.l 71806893608) .e)) (.n 71806902187 (.n 71806902122 (.l
    71806893738) .e) (.l 71807168297))))))
  (.n 72891872572
  (.n 72606262572
(.n 71822525718 (.n 71822525587 (.n 71807442988 (.n 71807442987 (.l 71807442922) .e) (.n 71807451437 (.l 71807451372)
    .e)) (.n 71822525653 (.n 71822525652 (.l 71822525588) .e) (.l 71822525717))) (.n 71858226968 (.n 71858226902 (.n
    71840925527 (.l 71840376277) .e) (.n 71858226967 (.l 71858226903) .e)) (.n 72605987947 (.n 71858776217 (.l
    71858776152) .e) (.l 72605988077))))
(.n 72843885992 (.n 72843611107 (.n 72841414367 (.n 72841414115 (.l 72841414107) .e) (.n 72841688992 (.l 72841688732)
    .e)) (.n 72843885732 (.n 72843611367 (.l 72843611115) .e) (.l 72843885740))) (.n 72879312357 (.n 72877115357 (.n
    72858676877 (.l 72858676747) .e) (.n 72877115617 (.l 72877115365) .e)) (.n 72891597947 (.n 72879312617 (.l
    72879312365) .e) (.l 72891598077)))))
  (.n 74021160535
(.n 73786077048 (.n 73005842077 (.n 73005368747 (.n 73001448077 (.l 73001447947) .e) (.n 73005841947 (.l 73005368877)
    .e)) (.n 73023692572 (.n 73023219372 (.l 73019298572) .e) (.l 73786076983))) (.n 74018971985 (.n 74001383048 (.n
    74001382983 (.l 73821778233) .e) (.n 74018963539 (.l 74018963535) .e)) (.n 74018988885 (.n 74018980439 (.l
    74018980435) .e) (.l 74018988889))))
(.n 74071687048 (.n 74036831060 (.n 74021185885 (.n 74021177435 (.l 74021168985) .e) (.n 74036814164 (.l 74036814160)
    .e)) (.n 74039028060 (.n 74039011160 (.l 74036831064) .e) (.l 74071686983))) (.n 74126375448 (.n 74107388233 (.n
    74076081048 (.l 74076080983) .e) (.n 74126375383 (.l 74111782233) .e)) (.n 74130769448 (.n 74130769383 (.l
    74126924633) .e) (.l 74131318633)))))))))

private def k3Tree00 : BinTree K3Node :=
  (.b
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 39920395139 2866560)) (.v (.n4 11705345 34410
    [41539035,41539035,41539035,41539035,42798762,42798762,42985316,42985316,21522576,41539035,42798762,42985316,21942480,41539035,42985316,42984886,42984886,42984886,42984886,21519996,21613308,41539035,42798762,44612126,44612126,32580948,41539035,4307412,42798762])))
    (.v (.n6 62436456370 2866592))) (.b (.v (.n6 58864357775 2451872)) (.v (.n6 75199619459 2866560)))) (.b (.b (.v (.n6
    50653336719 2451840)) (.v (.n6 74946925641 2797440))) (.b (.v (.n6 61167393133 2866592)) (.v (.n5 905609733 1398720
    [125449638,173263398])))))
(.b (.b (.b (.b (.v (.n6 49437855116 2866560)) (.v (.n4 2628 38310
    ([50473441,50473441,50473441,50473441,50479746,50759682,50479746,50753377,50479746,50473441,50744202,50753377,50744202,50473441,50753377,50479746,50737897,50759682,50737897,50479746,50759682,50473441,49609488,50479746,49601713,50479746,50473441,50479746,39095682,50473441,50479746,39078042]
    ++
    [50759682,50473441,50753377,50759682,50744202,50737897,50744202,50479746,47603280,47603280,50473441,47603280,47603280,39000210,38986890,4655024,4647929,4661319,4641634,2001997,1995702,39000210,8527542,39000210,39000210,8533837,39000210,38986890,38986890,38986890,38986890,8520517]
    ++
    [8514222,4501666,4507961,4515056,1988677,39000210,4521351,1982382,38986890,47603280,47603280,47603280,47603280,47603280,47603280,47603280,47603280,47603280,47603280,47603280,47603280,4608368,4561712,4601273,4614663,4568007,4594978]))))
    (.v (.n6 65844776160 2866560))) (.b (.v (.n6 61166260625 2866560)) (.v (.n5 760590821 984017
    [64236966,159041958])))) (.b (.b (.v (.n6 58775104781 2866592)) (.v (.n6 75019448163 2866560))) (.b (.v (.n6
    61186895727 2451840)) (.v (.n5 960568534 1356480 [125447478,137391414,173604930]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 44743410934 2866561)) (.v (.n4 2370 44400
    ([48986679,48986679,48986679,48986679,48607176,48566790,47580709,47580709,48653832,48986679,48551250,47580709,48697608,48986679,47580709,47565169,47565169,47565169,47565169,48638292,48684588,48986679,48769680,49229505,49229505,48749994,48986679,37369350,37975728,48986679,37351650,37957668]
    ++
    [39263496,48986679,47580709,47580709,39278676,47565169,47565169,47557394,47557394,47557394,48986679,47557394,47557394,8334438,8347038,4400664,1568453,1581483,4398564,47557394,1070982,928914,977730,1475141,8287782,3755305,8393869,8714166,8300382,3768625,3058440,8380549]
    ++
    [2871816,3914628,1521797,3073620,2886996,960090,915594,2840280,2825220,3902088,1053282,1534827,1488171,47557394,8700846,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,47557394,4727256,47557394,47557394,47557394]
    ++ [4725156,47557394,47557394,1425245,1471901,3201438,1440435,1487091,3214458])))) (.v (.n6 63597244762 2797440)))
    (.b (.v (.n6 58882208335 2866592)) (.v (.n5 650972611 984002 [])))) (.b (.b (.v (.n6 53009627728 2866563)) (.v (.n6
    74982648398 2866560))) (.b (.v (.n6 61168762032 2866560)) (.v (.n5 941045267 949440 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49455975674 2866560)) (.v (.n6 68293126035 2866560))) (.b (.v (.n6 61167088595 2866592)) (.v (.n5
    815532734 965760 [62743974,158286822])))) (.b (.b (.v (.n6 58811076634 2866594)) (.v (.n6 75163111213 2451857))) (.b
    (.v (.n6 61203647860 2866560)) (.v (.n5 1154140802 1398729 [63536946,126242610])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 43581459495 2866560)) (.v (.n4 11139078 38130
    [4890354,6616806,6756534,7603032,4937010,6803190,5076978,6663462,5310258,14344842,14391498,15246006,15619254,16218762,20045094,10519050,17097666,17190558,20153251,10798986,17750430,18067242,18393834,24874003,25341668,33117234,31201098])))
    (.v (.n6 62436980285 2866592))) (.b (.v (.n6 58865215974 2866592)) (.v (.n6 75200151272 2866560)))) (.b (.b (.v (.n6
    51777376843 2797440)) (.v (.n6 74980709123 2866560))) (.b (.v (.n6 61168217010 2451840)) (.v (.n5 941001439 949440
    [125494134,137391414])))))
(.b (.b (.b (.v (.n6 49454036333 2866560)) (.v (.n6 67149519803 2866560))) (.b (.v (.n6 61166556584 2866560)) (.v (.n5
    760848480 1433280 [126201534,173269878])))) (.b (.b (.v (.n6 58793229965 2451872)) (.v (.n6 75055140822 2451840)))
    (.b (.v (.n6 61202515154 2866560)) (.v (.n5 1152449943 1433287 [17960694,62743974,125589606]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47063164031 2866560)) (.v (.n4 13936150 43260
    [42218154,42218154,42218154,42218154,44457642,44457642,24208868,24488804,26771808,42218154,44457642,24649508,27074640,42218154,28676954,44830395,44830395,44830395,44830395,26915676,26962362,42218154,44457642,27567350,27614006,34939668,42218154])))
    (.v (.n6 63597245492 2797440))) (.b (.v (.n6 60080671639 2866576)) (.v (.n5 722666971 1433280
    [125455038,128441022,173225202,176209206])))) (.b (.b (.v (.n6 57614788611 2866560)) (.v (.n6 75019431263 2866560)))
    (.b (.v (.n6 61186861539 2451840)) (.v (.n5 941551673 1397760 [125447478,137391414,173231682])))))
(.b (.b (.b (.v (.n6 49456254858 2866562)) (.v (.n6 68309861260 2451840))) (.b (.v (.n6 61167359071 2866560)) (.v (.n5
    904785789 410880 [])))) (.b (.b (.v (.n6 58811110635 2451872)) (.v (.n6 75199597273 2866561))) (.b (.v (.n6
    61240962850 2866578)) (.v (.n5 1156917417 949440 [62741814,125447478,137391414]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42314022408 2866560)) (.v (.n4 11701128 42390
    [40677061,40677061,40677061,40677061,12128654,12175310,9795284,9837625,13428182,40677061,19359294,18146168,23365910,40677061,21818312,40910101,40910101,40910101,40910101,13412632,13665712,40677061,23156586,13476613,13523269,31722564,40677061,9745188])))
    (.v (.n6 62436954657 2866592))) (.b (.v (.n6 58864628578 2866592)) (.v (.n6 75199636357 2866560)))) (.b (.b (.v (.n6
    50653370783 2797456)) (.v (.n6 74980425339 2866561))) (.b (.v (.n6 61167946595 2866560)) (.v (.n5 924318027 1397760
    [125449638,137393574,173412006])))))
(.b (.b (.b (.b (.v (.n6 49438403974 2866560)) (.v (.n4 17661418 44610
    [45394422,45477834,45477834,45477834,45394422,30228822,45394422,30277273,45394422,45477834,32087982,32414664,32834568,45477834,33481057,45394422,30507973,30274623,30881241,45394422,31328586,45477834,33137190,45394422,33506293,45394422,45477834])))
    (.v (.n6 65845325546 2866560))) (.b (.v (.n6 61166264459 2866560)) (.v (.n5 760835618 1433284 [180135870])))) (.b
    (.b (.v (.n6 58775379340 2451872)) (.v (.n6 75019465459 2866561))) (.b (.v (.n6 61200858565 2866560)) (.v (.n5
    1050645528 1433280 [62743974,125449638,158287902,173217822]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47027175013 2866560)) (.v (.n4 14485402 34830
    [44773824,44773824,44773824,44773824,25504896,26357664,45053750,45053750,27096600,44773824,25971456,45053750,27276744,44773824,45053750,45146652,45146652,45146652,45146652,28443804,28969980,44773824,28799652,28676654,28723310,36515172,44773824])))
    (.v (.n6 63597245282 2797440))) (.b (.v (.n6 58883615861 2866592)) (.v (.n5 670492562 1432321 [])))) (.b (.b (.v
    (.n6 56345484601 2866560)) (.v (.n6 75019190825 2866561))) (.b (.v (.n6 61186857564 2795521)) (.v (.n5 941336319
    1155841 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49456246343 2866560)) (.v (.n6 68309810282 2866560))) (.b (.v (.n6 61167088866 1898880)) (.v (.n5
    904236530 1433296 [73293630])))) (.b (.b (.v (.n6 58811080980 2866592)) (.v (.n6 75164205488 2866577))) (.b (.v (.n6
    61204712429 2866560)) (.v (.n5 1156355557 1398720 [62743974,125449638,173263398])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742290986 2866560)) (.v (.n4 13931925 44400
    [41661702,41661702,41661702,41661702,41381616,12641670,41381616,41475318,41381616,41661702,43384484,43384484,43384484,41661702,44226877,41381616,41475318,41796490,41796490,41381616,22483881,41661702,25536027,41381616,41475318,41381616,41661702,43385779,41661702,43385779,43385779])))
    (.v (.n6 63597021570 2712960))) (.b (.v (.n6 58880269125 2866592)) (.v (.n6 75200768652 2451848)))) (.b (.b (.v (.n6
    51777385231 2866560)) (.v (.n6 74981537359 2866561))) (.b (.v (.n6 61168736090 2866560)) (.v (.n5 941032068 1114562
    [])))))
(.b (.b (.b (.v (.n6 49455130611 2866560)) (.v (.n6 68291976835 2866560))) (.b (.v (.n6 61167084443 2866592)) (.v (.n5
    779282231 1398728 [126196134,173636646])))) (.b (.b (.v (.n6 58793813420 2797456)) (.v (.n6 75055166702 2451840)))
    (.b (.v (.n6 61202515362 2866560)) (.v (.n5 1153029942 1433280 [62749374,125455038,173503158]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 48293466924 2866561)) (.v (.n4 11105081 42390
    ([38013384,38013384,38013384,38013384,38060040,38060040,38060030,38060030,38153352,38013384,38060040,38060030,38153352,38013384,38060030,42453514,42453514,42453514,42453514,19198356,19571244,38013384,38060040,19182806,19556054,30369540,38013384,38021124,38021124,38013384,38021124,42453514]
    ++ [42453514])))) (.v (.n6 63597296260 1968000))) (.b (.v (.n6 61150645098 2451876)) (.v (.n5 742465319 481939
    [41842086])))) (.b (.b (.v (.n6 57615080468 2866560)) (.v (.n6 75019444067 2797457))) (.b (.v (.n6 61186878821
    2866592)) (.v (.n5 942168652 1397760 [125449638,137393574,173231682])))))
(.b (.b (.b (.v (.n6 49457078867 2866560)) (.v (.n6 74929083982 2866560))) (.b (.v (.n6 61167363221 2866561)) (.v (.n5
    905575539 1225936 [63495870,159047358])))) (.b (.b (.v (.n6 58863533705 2866594)) (.v (.n6 75199601498 2866560)))
    (.b (.v (.n6 61240992629 2866608)) (.v (.n4 11113597 44760
    [39469105,39469105,39469105,39469105,40075458,40075458,6483248,6529904,7316226,39469105,40075458,17214158,17953824,39469105,20698568,42501475,42501475,42501475,42501475,43413090,43413090,39469105,40075458,20629232,20815856,30743328,39469105,6948793,17307505])))))))))
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 40009103302 2866560)) (.v (.n4 154001 29640
    ([38713434,38754145,40728817,40775473,38760090,41008753,38759660,39087157,38807281,38753285,39080082,39079652,39506261,38800266,39499676,40704522,40984638,42712110,42873433,40751178,42852078,40744373,41117621,40735628,41109056,45612552,45618367,3589561,1106983,502015,496200,1103268]
    ++
    [2176356,3567426,5353314,15006206,5349529,2180011,15012011,3651713,5751248,5950112,3645068,5956757,15851444,2596790,39174774,2830045,2783389,3202908,4615933,3621642,2787114,4755901,10915633,2833770,4593738,4733706,10891338,22837794]))))
    (.v (.n6 62436739458 2866608))) (.b (.v (.n6 58864358046 2866592)) (.v (.n6 75199632133 2866576)))) (.b (.b (.v (.n6
    50653345166 2451840)) (.v (.n6 74946947213 2866561))) (.b (.v (.n6 61167942381 2451840)) (.v (.n5 905880129 1156800
    [125449638,137393574,173269878])))))
(.b (.b (.b (.b (.v (.n6 49438395523 2866560)) (.v (.n4 17746828 44790
    [46046526,46084357,46084357,46084357,46046526,33636930,46046526,33583969,46046526,46084357,33665946,35121462,35494710,46084357,35488225,46046526,33712657,35221069,35594317,46046526,35808162,46084357,36311958,46046526,36258997,46046526,46084357])))
    (.v (.n6 65844793458 2866560))) (.b (.v (.n6 61166260634 2866560)) (.v (.n5 760831059 1433281 [179949246])))) (.b
    (.b (.v (.n6 58775375245 2866592)) (.v (.n6 75019448363 2866562))) (.b (.v (.n6 61186916860 2451840)) (.v (.n5
    978419154 701760 [62743974,113885430,125449638,137393574,158300862]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 45939668986 2866560)) (.v (.n4 11122113 34830
    [41461273,41461273,41461273,41461273,42627678,42627678,42627608,42627608,21211464,41461273,42627678,42627608,21257400,41461273,42627608,42670624,42670624,42670624,42670624,44023668,44023668,41461273,42627678,21299606,21346262,30963108,41461273,1803108,42627608])))
    (.v (.n6 63597245219 1898880))) (.b (.v (.n6 58882208671 2866592)) (.v (.n5 670487691 984006 [])))) (.b (.b (.v (.n6
    53009627799 2451840)) (.v (.n6 75001589218 2866560))) (.b (.v (.n6 61168770470 2866560)) (.v (.n5 941057486 949440
    [125441718,138877926])))))
(.b (.b (.b (.v (.n6 49455980036 2866561)) (.v (.n6 68309810152 2866560))) (.b (.v (.n6 61167088669 2866592)) (.v (.n5
    886385978 1433280 [125449638,173269878,179197350])))) (.b (.b (.v (.n6 58811080460 2866592)) (.v (.n6 75163385789
    2866576))) (.b (.v (.n6 61204712414 2866560)) (.v (.n5 1154145293 1433280 [63542526,125828286])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44741750376 2866560)) (.v (.n4 17730064 38310
    [45737880,45804426,45804426,45804426,45737880,31950594,45737880,31297830,45737880,45804426,31994670,32368008,32787912,45804426,34134296,45737880,35174343,32529802,35547591,45737880,33983658,45804426,32763942,45737880,36399080,45737880,45804426])))
    (.v (.n6 62437014085 2866592))) (.b (.v (.n6 58865490608 2451872)) (.v (.n6 75200151670 2866560)))) (.b (.b (.v (.n6
    51777381138 2866562)) (.v (.n6 74981266953 2866561))) (.b (.v (.n6 61168221235 2451840)) (.v (.n5 941019444 949440
    [125494134,137391414])))))
(.b (.b (.b (.v (.n6 49454315183 2866568)) (.v (.n6 68291959604 2866560))) (.b (.v (.n6 61167084434 2866593)) (.v (.n5
    760878136 1433280 [126201534,173316534])))) (.b (.b (.v (.n6 58793230303 2451872)) (.v (.n6 75055141159 2451840)))
    (.b (.v (.n6 61202515228 2866560)) (.v (.n5 1152454168 1225927 [62743974,125589606]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47099968006 2866560)) (.v (.n4 11701397 44550
    [39842118,39842118,39842118,39842118,6343110,6389766,6342740,6389396,7782816,39842118,18240240,18240590,21173088,39842118,23078744,42170233,42170233,42170233,42170233,14272470,14319126,39842118,23063274,14269940,14316596,31770480,39842118,3496944,39842118,42170233])))
    (.v (.n6 63597287808 2797456))) (.b (.v (.n6 61131653196 2451840)) (.v (.n5 724040031 1220161 [])))) (.b (.b (.v
    (.n6 57614813961 2866560)) (.v (.n6 75019443740 2866560))) (.b (.v (.n6 61186861797 2451840)) (.v (.n5 941606735
    1397760 [125455938,137424750,173231682])))))
(.b (.b (.b (.v (.n6 49457078534 2866560)) (.v (.n6 74910134341 2866560))) (.b (.v (.n6 61167362960 2866560)) (.v (.n5
    905352531 1433296 [62749374,86637246,158300862,182188734])))) (.b (.b (.v (.n6 58862410050 2451872)) (.v (.n6
    75199597670 2855040))) (.b (.v (.n6 61240988407 2866576)) (.v (.n4 11109371 34830
    [40822129,40822129,40822129,40822129,41242033,41242033,10962229,11008885,12028897,40822129,41242033,10977785,12490277,40822129,14867288,42244260,42244260,42244260,42244260,42570852,42570852,40822129,41242033,19227302,19600550,30636516,40822129,1756452,14773976]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42332147658 2866565)) (.v (.n4 10589957 34410
    [40650966,40650966,40650966,40650966,40744278,40744278,11538192,19377380,13237248,40650966,40744278,11677800,13264104,40650966,21487280,11815548,19423606,11862204,22061907,13308540,13355196,40650966,40744278,14192414,23663582,30061524,40650966,6077150])))
    (.v (.n6 62436954797 2451872))) (.b (.v (.n6 58864632465 2451872)) (.v (.n6 75199657747 2866560)))) (.b (.b (.v (.n6
    51776827464 2451840)) (.v (.n6 74980708213 2866560))) (.b (.v (.n6 61167946607 2866560)) (.v (.n5 940997801 701760
    [114258678,126202614,138146550])))))
(.b (.b (.b (.b (.v (.n6 49453474410 2866560)) (.v (.n4 4168 22950
    ([51309329,51309329,51309329,51309329,51207492,50935266,51207492,50937776,51207492,51309329,50983662,50983592,49444104,51309329,51023588,51207492,51067789,51052239,51130770,51207492,50826474,51309329,51008538,51207492,50813504,51207492,51309329,51207492,50899800,51309329,51207492,45702564]
    ++
    [46168584,51309329,46396919,46831368,50899800,51075559,51075559,51207492,45684854,46155554,51309329,46381739,46809768,29519562,30114210,29521652,29468696,30099020,29453646,29752842,51309329,29612874,29417840,29659530,29567298,29380674,29706161,29846154,29799498,31476894,29604469,51309329]
    ++
    [31527175,31573981,29661620,29614964,29404890,29754932,29708261,51309329,29848244,29565068,29378444,29801588,51309329,29591499,31461284,31570971,31524225]))))
    (.v (.n6 67114984763 2797440))) (.b (.v (.n6 61166264858 2866560)) (.v (.n5 760844060 1433280 [])))) (.b (.b (.v
    (.n6 58775396643 2866592)) (.v (.n6 75037882103 2451840))) (.b (.v (.n6 61201966107 2451840)) (.v (.n5 1148567172
    1225922 [62750274,125455938]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062609960 2866562)) (.v (.n4 13336200 30750
    [40387110,40393045,40393045,40393045,40387110,22151064,40387110,40486897,40387110,40480422,40480422,40480422,40480422,40393045,40486897,40387110,22143919,27935898,28458289,40387110,28435074,40393045,27049134,40387110,27042529,40387110,40393045])))
    (.v (.n6 63597245296 2797440))) (.b (.v (.n6 60080140070 2866560)) (.v (.n5 688334603 1433285 [17960694])))) (.b (.b
    (.v (.n6 56416874361 2866560)) (.v (.n6 75019431118 2866560))) (.b (.v (.n6 61186857574 2795520)) (.v (.n5 941336727
    1155840 [125494134,137438070])))))
(.b (.b (.b (.v (.n6 49456250703 2866560)) (.v (.n6 68309827458 2866560))) (.b (.v (.n6 61167354836 2866560)) (.v (.n5
    904511220 1398720 [125449638,173263398,179197350])))) (.b (.b (.v (.n6 58811106341 2866592)) (.v (.n6 75164449758
    2866576))) (.b (.v (.n6 61240747584 2866609)) (.v (.n5 1156916938 949441 [62741814,125494134,137438070])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44743402484 2866561)) (.v (.n4 13931929 44550
    [41708358,41708358,41708358,41708358,41848326,41848326,41428272,41521944,41428272,41708358,41848326,43431140,43431140,41708358,44273528,41428272,41521944,41843146,41843146,41428272,44272233,41708358,41848326,41428272,41521944,41428272,41708358,43527037,43527037,43527037])))
    (.v (.n6 63597021633 2797440))) (.b (.v (.n6 58881384525 2866592)) (.v (.n6 75237019150 2797440)))) (.b (.b (.v (.n6
    51777685535 2313601)) (.v (.n6 74982640085 2866560))) (.b (.v (.n6 61168753570 2866560)) (.v (.n5 941032136 949440
    [125449608,138877926])))))
(.b (.b (.b (.v (.n6 49455151930 2866560)) (.v (.n6 68292576775 2866569))) (.b (.v (.n6 61167088464 2866595)) (.v (.n5
    796575160 1432320 [125455038,173310054])))) (.b (.b (.v (.n6 58811076170 2797440)) (.v (.n6 75125453670 2866560)))
    (.b (.v (.n6 61202532459 2866560)) (.v (.n5 1153549357 1433284 [62743974,125449638]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49435623526 2866560)) (.v (.n4 11117953 42390
    ([41274649,41274649,41274649,41274649,42547326,42547326,42547256,42547256,43754952,41274649,42547326,42547256,43754952,41274649,42547256,42546826,42546826,42546826,42546826,20551380,20877612,41274649,42547326,20535830,20862422,30836100,41274649,38114356,38114356,41274649,38114356,42546826]
    ++ [42546826])))) (.v (.n6 64794403533 1898880))) (.b (.v (.n6 61164870283 2866560)) (.v (.n5 742989218 972480
    [])))) (.b (.b (.v (.n6 58775079301 2866592)) (.v (.n6 75019447961 2866560))) (.b (.v (.n6 61186887284 2866593)) (.v
    (.n5 960568513 984005 [62743974,125496294,137440230,158300862])))))
(.b (.b (.b (.v (.n6 50653328007 2451840)) (.v (.n6 74929088272 2866560))) (.b (.v (.n6 61167363296 2866560)) (.v (.n5
    905605500 1225936 [64283622,158300862])))) (.b (.b (.v (.n6 58863534226 2866594)) (.v (.n6 75199602229 2866560)))
    (.b (.v (.n6 62436452142 2451872)) (.v (.n4 222721 29670
    ([42905994,42952650,42963320,43154324,42959665,43668085,42961765,43195045,43146289,42950370,43183650,43659510,43846134,43139274,43839649,42925995,43650210,43159275,43849779,43129949,43827514,43118554,43821029,43116999,43817384,46826148,46827703,14694164,15148819,14688229,14676834,15141804]
    ++
    [17288520,14669789,17283575,25043766,17305850,17294455,25034586,14658394,15119529,17277640,14652459,17266245,25019916,15053952,15052902,15059377])))))))))))

private def k3Tree01 : BinTree K3Node :=
  (.b
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 39938816205 2451846)) (.v (.n4 17687361 22950
    [45525000,45431383,45431383,45431383,45525000,30686562,45525000,30315824,45525000,45431383,30315054,30548264,30921672,45431383,33294433,45525000,34316095,35259375,36015931,45525000,35992926,45431383,34025754,45525000,34623697,45525000,45431383])))
    (.v (.n6 62436739446 2866608))) (.b (.v (.n6 58864357906 2866592)) (.v (.n6 75199632113 2866576)))) (.b (.b (.v (.n6
    50653344972 2451840)) (.v (.n6 74946934603 2866560))) (.b (.v (.n6 61167942371 2866592)) (.v (.n5 905622932 1398720
    [125449638,173263398])))))
(.b (.b (.b (.b (.v (.n6 49438391363 2866564)) (.v (.n4 17730001 29640
    [45612552,45618367,45618367,45618367,45612552,34523569,45612552,31855477,45612552,45618367,31848402,31847972,32694485,45618367,32687900,45612552,34499454,35713710,35875033,45612552,35853678,45618367,34585781,45612552,34577216,45612552,45618367,32036406])))
    (.v (.n6 65844776286 2866560))) (.b (.v (.n6 61166260629 2866560)) (.v (.n5 760830995 1398737 [])))) (.b (.b (.v
    (.n6 58775375115 2797474)) (.v (.n6 75019448282 2866560))) (.b (.v (.n6 61186895734 2866593)) (.v (.n5 978415717
    1356480 [125449638,173263398]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 44743414964 2866560)) (.v (.n4 14485400 43680
    [44693472,44693472,44693472,44693472,25424544,25891104,44973398,44973398,26818824,44693472,26204736,44973398,27236568,44693472,44973398,45206713,45206713,45206713,45206713,28596732,28923324,44693472,28755156,28596302,28643048,36481476,44693472])))
    (.v (.n6 63597245152 2797440))) (.b (.v (.n6 58882208604 2866592)) (.v (.n5 670483466 984006 [26918646])))) (.b (.b
    (.v (.n6 53009627797 2451840)) (.v (.n6 75001580442 2451840))) (.b (.v (.n6 61168770467 2866560)) (.v (.n5 941057471
    949440 [125494134,137391414])))))
(.b (.b (.b (.v (.n6 49455975813 2866560)) (.v (.n6 68309809765 2866560))) (.b (.v (.n6 61167088603 2866592)) (.v (.n5
    866853413 1398720 [125449638,137393574,173318694])))) (.b (.b (.v (.n6 58811080330 2866594)) (.v (.n6 75163385773
    2866577))) (.b (.v (.n6 61204437795 2866560)) (.v (.n5 1154145163 1433282 [62743974,125449638])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44741746151 2866560)) (.v (.n4 11139206 34830
    [41647897,41647897,41647897,41647897,42766536,42766536,42813182,42813182,21404568,41647897,42766536,42813182,21444024,41647897,42813182,43466986,43466986,43466986,43466986,44396916,44396916,41647897,42766536,23212502,23259158,31383012,41647897,2269668,42813182])))
    (.v (.n6 62436988735 2866592))) (.b (.v (.n6 58865490602 2451872)) (.v (.n6 75200151282 2451840)))) (.b (.b (.v (.n6
    51777380939 2866560)) (.v (.n6 74980983817 2866560))) (.b (.v (.n6 61168221227 2451840)) (.v (.n5 941002479 949440
    [125441718,138924582])))))
(.b (.b (.b (.v (.n6 49454036341 2866561)) (.v (.n6 68291959400 2866560))) (.b (.v (.n6 61167084304 1898880)) (.v (.n5
    760878121 699840 [125449638,137393574])))) (.b (.b (.v (.n6 58793230160 2451872)) (.v (.n6 75055140832 2451840)))
    (.b (.v (.n6 61202515226 2866561)) (.v (.n5 1152450470 1225922 [26918646,62749374,125455038]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47082121722 2866560)) (.v (.n4 17730188 44790
    [45954109,45954109,45954109,45954109,45859902,31444098,45859902,32983321,45859902,45954109,35782206,35969870,36523272,45954109,36515677,46650979,46650979,46650979,46650979,45859902,34194642,45954109,36992682,45859902,34985029,45859902,45954109])))
    (.v (.n6 63597262459 2797441))) (.b (.v (.n6 60080697783 2866576)) (.v (.n5 724035806 1433284 [17960694])))) (.b (.b
    (.v (.n6 57614788676 2866560)) (.v (.n6 75019435609 2866565))) (.b (.v (.n6 61186861791 2451840)) (.v (.n5 941577160
    1397760 [125447478,137391414,173231682])))))
(.b (.b (.b (.v (.n6 49457074314 2866560)) (.v (.n6 74909272179 2866560))) (.b (.v (.n6 61167359138 2866560)) (.v (.n5
    904785853 1432336 [126942630,173263398])))) (.b (.b (.v (.n6 58847914538 2866592)) (.v (.n6 75199597541 2866560)))
    (.b (.v (.n6 61240962859 2866578)) (.v (.n5 1156925402 984001 [62790630,125496294,137440230,158286822]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42314030930 2866560)) (.v (.n4 11139013 34830
    [40728817,40728817,40728817,40728817,41008753,41008753,10355701,10402357,11982241,40728817,41008753,10371257,12443621,40728817,15426110,42712110,42712110,42712110,42712110,42852078,42852078,40728817,41008753,17969840,18343088,31056420,40728817,2176356,15006206,4662589,4615933])))
    (.v (.n6 62436954671 2866592))) (.b (.v (.n6 58864632400 2451872)) (.v (.n6 75199645332 2866560)))) (.b (.b (.v (.n6
    51775454337 2797440)) (.v (.n6 74980430273 2866561))) (.b (.v (.n6 61167946604 2866560)) (.v (.n5 940997539 949441
    [])))))
(.b (.b (.b (.b (.v (.n6 49438404226 2866562)) (.v (.n4 17729545 27060
    [45468804,46311762,46311762,46311762,45468804,32250726,45468804,32185844,45468804,46311762,32174994,32267876,33347784,46311762,32921180,45468804,32278726,32185354,32931850,45468804,33330424,46311762,32903850,45468804,33319574,45468804,46311762])))
    (.v (.n6 65882176258 2866576))) (.b (.v (.n6 61166264851 2866560)) (.v (.n5 760843923 1433281 [])))) (.b (.b (.v
    (.n6 58775379470 2866592)) (.v (.n6 75019478125 2866561))) (.b (.v (.n6 61201965514 2866560)) (.v (.n5 1050663477
    984000 [62796030,125455038,137398974,158300862]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062331110 2866562)) (.v (.n4 222852 30750
    ([49671654,49677589,49677589,49677589,49671654,45105846,49671654,49724785,49671654,49718310,49718310,49718310,49718310,49677589,49724785,49671654,45098821,45291930,45347761,49671654,45324546,49677589,45338286,49671654,45331681,49671654,49677589,49671654,23130865,49677589,49671654,23123850]
    ++
    [25830438,49677589,49724785,49724785,49718310,25836373,49718310,49671654,27975774,28022430,49677589,28028785,28169678,21724710,22850394]))))
    (.v (.n6 63597245290 2797440))) (.b (.v (.n6 58902273459 2866593)) (.v (.n5 670496787 1225926
    [62743974,158295462])))) (.b (.b (.v (.n6 56364446730 2866560)) (.v (.n6 75019431061 2866560))) (.b (.v (.n6
    61186857570 2795521)) (.v (.n5 941336327 1155840 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49456246408 2866562)) (.v (.n6 68309810286 2866560))) (.b (.v (.n6 61167105770 1898880)) (.v (.n5
    904236871 1433296 [])))) (.b (.b (.v (.n6 58811106338 2866592)) (.v (.n6 75164209733 2866576))) (.b (.v (.n6
    61240747570 2866608)) (.v (.n5 1156372197 1225929 [63490470,126196134,158300862])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742299238 2866560)) (.v (.n4 13932392 38130
    [41888562,12868710,12868290,13761474,41888562,12914946,41888562,12962022,41888562,44361480,44361480,44361480,44361480,23450017,23589985,41888562,23972563,23972553,24352291,41888562,25635999,23434467,23641431,41888562,24360457,41888562,34743719,41888562,12075378,44361480])))
    (.v (.n6 63597021620 2797440))) (.b (.v (.n6 58881109771 2451872)) (.v (.n6 75219168529 2866576)))) (.b (.b (.v (.n6
    51777385292 2797441)) (.v (.n6 74982639948 2866560))) (.b (.v (.n6 61168736610 2866560)) (.v (.n5 941032121 949440
    [125494134,137391414])))))
(.b (.b (.b (.v (.n6 49455139061 2866560)) (.v (.n6 68291993733 2866560))) (.b (.v (.n6 61167084513 2866594)) (.v (.n5
    796541159 717120 [])))) (.b (.b (.v (.n6 58811072075 2451872)) (.v (.n6 75055175154 2866560))) (.b (.v (.n6
    61202515422 2855040)) (.v (.n5 1153544218 1433283 [62837286,125589606]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49435619236 2866562)) (.v (.n4 14482097 44400
    [43901175,43901175,43901175,43901175,43807698,20993094,43807698,43854534,43807698,43901175,44927472,44927472,44927472,43901175,45240414,43807698,43854534,44925427,44925427,43807698,26636365,43901175,26702442,43807698,43854534,43807698,43901175,25143373,25285506])))
    (.v (.n6 63597308936 2797440))) (.b (.v (.n6 61164865986 2866560)) (.v (.n5 742980638 1433280 [])))) (.b (.b (.v
    (.n6 57615088788 2866560)) (.v (.n6 75019447433 2866560))) (.b (.v (.n6 61186887269 2866593)) (.v (.n5 960560802
    701760 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49475221084 2866561)) (.v (.n6 74929088142 2866560))) (.b (.v (.n6 61167363290 2866560)) (.v (.n5
    905592819 1225939 [64236966,158300862])))) (.b (.b (.v (.n6 58863533900 2451872)) (.v (.n6 75199601766 2866560)))
    (.b (.v (.n6 61241017985 2866576)) (.v (.n4 14476879 36120
    [15796578,16032138,16182776,16886996,15929501,19966837,16925617,17260244,16972273,15889890,17056290,19905126,20611446,16683042,20325025,16067189,19808994,18253006,20521779,16722653,20359546,18159694,20772970,19462407,21095912,35068836,35292281,15059377])))))))))
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42294249412 2866560)) (.v (.n4 11705093 44790
    [5783478,5830129,5970102,6250033,5823474,6716418,5963437,6710113,6243378,5952462,6698778,15852534,16412406,6232393,16405381,5945797,6692473,15839214,16418701,6225738,16399086,23715378,23855346,23708713,23848681,31910838,31904173,42891924,42891924,42891924,42891924,42891924])))
    (.v (.n6 62436954269 2451872))) (.b (.v (.n6 58864628442 2797441)) (.v (.n6 75199636342 2866560)))) (.b (.b (.v (.n6
    50653345303 2451840)) (.v (.n6 74979863480 2866560))) (.b (.v (.n6 61167942647 2866592)) (.v (.n5 905880136 1398720
    [126201534,138145470,173223222])))))
(.b (.b (.b (.b (.v (.n6 49438395718 2866560)) (.v (.n4 17746913 44790
    [46186494,46420849,46420849,46420849,46186494,33823554,46186494,33777013,46186494,46420849,34785760,35916384,36056352,46420849,36048397,46186494,34552450,35409763,35689699,46186494,36368034,46420849,36218646,46186494,36165685,46186494,46420849])))
    (.v (.n6 65845325536 2866560))) (.b (.v (.n6 61166260691 2866560)) (.v (.n5 760831125 404169 [])))) (.b (.b (.v (.n6
    58775378951 2866592)) (.v (.n6 75019465450 2866560))) (.b (.v (.n6 61200854341 2866560)) (.v (.n5 978419158 1114560
    [125449638,137393574,173209902]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 46991208122 2866560)) (.v (.n4 14477482 34410
    [44571720,44571720,44571720,44571720,44851656,44851656,44897232,44897232,26207616,44571720,44851656,44897232,26487552,44571720,44897232,44894292,44894292,44894292,44894292,26191716,26471652,44571720,44851656,45265310,45265310,36080148,44571720,17837652,44851656])))
    (.v (.n6 63597245228 2797440))) (.b (.v (.n6 58882208863 2866592)) (.v (.n5 670488207 1220167 [41848566])))) (.b (.b
    (.v (.n6 56345471865 2866560)) (.v (.n6 75019173141 2866562))) (.b (.v (.n6 61168770483 2866560)) (.v (.n5 941058007
    1419840 [125449638,173310054])))))
(.b (.b (.b (.v (.n6 49455980298 2866560)) (.v (.n6 68309810217 2866560))) (.b (.v (.n6 61167088855 2866592)) (.v (.n5
    904228421 1433296 [])))) (.b (.b (.v (.n6 58811080850 2866594)) (.v (.n6 75163385853 2866576))) (.b (.v (.n6
    61204712422 2451840)) (.v (.n5 1154145342 1433280 [62743974,125449638,173363190])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742025068 2866560)) (.v (.n4 11109306 42390
    [40621465,40621465,40621465,40621465,40806469,40806469,40806049,40806049,41373361,40621465,40806469,40806049,41373361,40621465,40806049,9497293,9543949,9528399,14833162,11917945,12381915,40621465,40806469,11902405,12368965,30416196,40621465,38021124,38021124,38021124,38021124])))
    (.v (.n6 63596746996 2855040))) (.b (.v (.n6 58865765229 2451872)) (.v (.n6 75200185609 2866560)))) (.b (.b (.v (.n6
    51777385220 2866560)) (.v (.n6 74981524361 2866560))) (.b (.v (.n6 61168495852 2451840)) (.v (.n5 941019459 949448
    [53783862,125447478,137391414])))))
(.b (.b (.b (.v (.n6 49454864433 2866560)) (.v (.n6 68291976825 2866561))) (.b (.v (.n6 61167084436 2866592)) (.v (.n5
    779282219 972488 [63490470,158286822])))) (.b (.b (.v (.n6 58793813412 2797456)) (.v (.n6 75055149268 2866560))) (.b
    (.v (.n6 61202515293 2866560)) (.v (.n5 1152462618 1433283 [62743974,125589606,173551974]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47099972296 2866560)) (.v (.n4 180017 44790
    ([50246371,50246371,50246371,50246371,39748861,39795517,39748371,39795057,40442376,50246371,43341528,43341158,43988232,50246371,44680477,50290147,50290147,50290147,50290147,42079501,42126157,50246371,44665002,42076851,42123537,46374168,50246371,2937462,3497304,50246371,40867350,40912921]
    ++
    [40960662,50246371,40912921,40960662,9887556,50290147,50290147,40864340,40909911,40957652,50246371,40909911,40957652]))))
    (.v (.n6 63597292035 1968000))) (.b (.v (.n6 61131661644 2451841)) (.v (.n5 724048481 1433280
    [125455038,173503158])))) (.b (.b (.v (.n6 57615071749 2866561)) (.v (.n6 75019443935 2866560))) (.b (.v (.n6
    61186861799 2451840)) (.v (.n5 942165282 984008 [63490470,160532790])))))
(.b (.b (.b (.v (.n6 49457078661 2866560)) (.v (.n6 74929083852 2866560))) (.b (.v (.n6 61167363156 2866560)) (.v (.n5
    905575275 1225936 [62749374,158300862])))) (.b (.b (.v (.n6 58863530064 2866592)) (.v (.n6 75199598004 2866560)))
    (.b (.v (.n6 61240988409 2866577)) (.v (.n4 14476945 35490
    [43077078,43077078,43077078,43077078,43263702,43263702,20076210,25069502,22288482,43077078,43263702,20402802,22735602,43077078,28019330,20213238,25159864,20493354,27754434,22552518,22779498,43077078,43263702,27675998,28282526,35426964,43077078]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42385986837 2866560)) (.v (.n4 17729993 44790
    [45579966,45661808,45661808,45661808,45579966,31257474,45579966,31810976,45579966,45661808,32319182,31899128,32739086,45661808,32730236,45579966,32140933,32467555,32887459,45579966,33381450,45661808,33232602,45579966,33177541,45579966,45661808,30106920])))
    (.v (.n6 62436954804 2866592))) (.b (.v (.n6 58864632665 2866593)) (.v (.n6 75200151138 2451840)))) (.b (.b (.v (.n6
    51776831949 2797440)) (.v (.n6 74980708741 2866560))) (.b (.v (.n6 61167946610 2866560)) (.v (.n5 940998004 1155848
    [])))))
(.b (.b (.b (.v (.n6 49454019370 2866560)) (.v (.n6 67149519527 2866560))) (.b (.v (.n6 61166264916 2866560)) (.v (.n5
    760847961 699848 [53786022,125449638,137393574])))) (.b (.b (.v (.n6 58793229770 2451872)) (.v (.n6 75037882627
    2797448))) (.b (.v (.n6 61202515024 2866560)) (.v (.n5 1152420433 1225925 [62749374,125455038]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062610622 2866560)) (.v (.n4 11705358 21450
    [39997902,39997902,39997902,39997902,40137690,40137690,7571912,18816158,8105088,39997902,40137690,7665224,8178600,39997902,24740240,43121489,43121489,43121489,43121489,44147946,44147946,39997902,40137690,24503180,27489014,32999592,39997902,11210070,18909365])))
    (.v (.n6 63597245363 2797442))) (.b (.v (.n6 60080156970 2866576)) (.v (.n5 722109206 1433288 [])))) (.b (.b (.v
    (.n6 56454798164 2866560)) (.v (.n6 75019431198 2866560))) (.b (.v (.n6 61186861342 2795520)) (.v (.n5 941551413
    1397760 [125449638,137393574,174724824])))))
(.b (.b (.b (.v (.n6 49456254598 2866560)) (.v (.n6 68309857035 2451840))) (.b (.v (.n6 61167359065 2866560)) (.v (.n5
    904785780 1432336 [71707326])))) (.b (.b (.v (.n6 58811106403 2866592)) (.v (.n6 75199597013 2866561))) (.b (.v (.n6
    61240962467 2451888)) (.v (.n5 1156916945 949440 [62741814,125447478,137391414])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44743410739 2866560)) (.v (.n4 13932457 44550
    [41941458,41941458,41941458,41941458,41801520,13014738,41801520,41848176,41801520,41941458,43617764,43617764,43617764,41941458,45053750,41801520,41848176,44600985,44600985,41801520,26403015,41941458,25722651,41801520,41848176,41801520,41941458,22952706,23046198])))
    (.v (.n6 63597022287 2797448))) (.b (.v (.n6 58881384859 2866594)) (.v (.n5 470805480 734400 [])))) (.b (.b (.v (.n6
    53009623574 2797440)) (.v (.n6 74982644439 2866560))) (.b (.v (.n6 61168753584 2866560)) (.v (.n5 941036344 1419841
    [125496294,173356710])))))
(.b (.b (.b (.v (.n6 49455971588 2866560)) (.v (.n6 68293126013 2866560))) (.b (.v (.n6 61167088528 2451840)) (.v (.n5
    815532725 965761 [62790630,107673702,158286822])))) (.b (.b (.v (.n6 58811076300 2866592)) (.v (.n6 75163111038
    2451856))) (.b (.v (.n6 61203064412 2451840)) (.v (.n5 1153560988 1433281 [62743974,125496294,173549814]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49437284146 2797473)) (.v (.n4 14476946 29670
    [43045962,43045962,43045962,43045962,17478474,24943974,43746342,43746342,22104438,43045962,17709474,43746342,22664310,43045962,43746342,20182242,20462178,25267236,28117302,22415250,26526948,43045962,26479182,27831361,27878017,35628198,43045962])))
    (.v (.n6 65843128532 2866560))) (.b (.v (.n6 61165144908 2866560)) (.v (.n5 760548051 734418 [53786022])))) (.b (.b
    (.v (.n6 58775100556 2866592)) (.v (.n6 75019448030 2866560))) (.b (.v (.n6 61186895719 2866593)) (.v (.n5 960568529
    1420800 [62743974,125449638,158286822,173217822])))))
(.b (.b (.b (.v (.n6 50653336654 2797457)) (.v (.n6 74929096722 2866560))) (.b (.v (.n6 61167363491 2866560)) (.v (.n5
    905609720 1398720 [125449638,173263398,179197350])))) (.b (.b (.v (.n6 58863534234 2451872)) (.v (.n6 75199619438
    2866560))) (.b (.v (.n6 62436452161 2855056)) (.v (.n4 11096361 22410
    [38897478,10959879,39111318,11146503,38897478,39111318,38897478,14734710,38897478,39111258,39111258,39111258,39111258,11130953,18318137,38897478,11333127,39111318,11379783,38897478,39111318,39531222,39531222,38897478,22958557,38897478,30173886,11491526,15177360]))))))))))

private def k3Tree10 : BinTree K3Node :=
  (.b
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 39938254277 2866598)) (.v (.n4 11701121 22950
    [38853192,5494832,9878016,13568480,38853192,9924672,38853192,5541488,38853192,39693000,39693000,39693000,39693000,7726855,8053537,38853192,18044311,23828655,24812011,38853192,24808446,13563390,13610046,38853192,23546569,38853192,31667863])))
    (.v (.n6 62436456647 2866592))) (.b (.v (.n6 58864357780 2451872)) (.v (.n6 75199632068 2866576)))) (.b (.b (.v (.n6
    50653341078 2797456)) (.v (.n6 74946934542 2866560))) (.b (.v (.n6 61167938153 2866560)) (.v (.n5 905618642 1225936
    [64236966,158300862])))))
(.b (.b (.b (.b (.v (.n6 49438387006 2866561)) (.v (.n4 17756082 42390
    [46793017,46793017,46793017,46793017,47026302,47026302,47073998,47073998,47160840,46793017,47026302,47073998,47160840,46793017,47073998,47071408,47071408,47071408,47071408,46559172,36853764,46793017,47026302,46559172,37084454,46559172,46793017,33075588,47071408])))
    (.v (.n6 65844776164 2866560))) (.b (.v (.n6 61166260626 2866560)) (.v (.n5 760822675 658577 [])))) (.b (.b (.v (.n6
    58775362311 2866592)) (.v (.n6 75019448227 2797457))) (.b (.v (.n6 61186895733 2866592)) (.v (.n5 978411492 1427520
    [114258678,125449638,138146550,173263398]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 44743411077 2866560)) (.v (.n4 14485404 36120
    [44727168,44727168,44727168,44727168,25458240,26311008,45007094,45007094,26863320,44727168,25924800,45007094,27189912,44727168,45007094,45240409,45240409,45240409,45240409,28817142,29156694,44727168,29092548,28816712,28863368,36609024,44727168])))
    (.v (.n6 63597245022 2797440))) (.b (.v (.n6 58882208400 2866592)) (.v (.n5 670483464 1433303 [17960694])))) (.b (.b
    (.v (.n6 53009627794 2451840)) (.v (.n6 74982648662 2866560))) (.b (.v (.n6 61168766261 2866592)) (.v (.n5 941057470
    949440 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49455975811 2866561)) (.v (.n6 68309809762 2866560))) (.b (.v (.n6 61167088596 2866593)) (.v (.n5
    866853150 1398722 [125542950,137393574,173505318])))) (.b (.b (.v (.n6 58811076697 2797440)) (.v (.n6 75163385724
    2451856))) (.b (.v (.n6 61204437789 2866560)) (.v (.n5 1154141125 1433281 [62743974,125449638,173225382])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44741745699 2866561)) (.v (.n4 11139076 38310
    [38296230,38296230,38296230,38296230,2417766,6576210,38342886,38342886,2557704,38296230,6560670,38342886,7267800,38296230,38342886,42292266,42292266,42292266,42292266,15274572,17331786,38296230,15548028,44329585,44329585,31087896,38296230,38319576,38319576,38319576,38319576])))
    (.v (.n6 62436988731 2866592))) (.b (.v (.n6 58865486377 2451872)) (.v (.n6 75200151280 2866560)))) (.b (.b (.v (.n6
    51777376844 2797440)) (.v (.n6 74980983365 2866560))) (.b (.v (.n6 61168221170 2795552)) (.v (.n5 941002229 1155848
    [125494134,137391414])))))
(.b (.b (.b (.v (.n6 49454036336 2866561)) (.v (.n6 68291959133 2866562))) (.b (.v (.n6 61166831195 2866560)) (.v (.n5
    760865393 1433280 [])))) (.b (.b (.v (.n6 58793230037 2451872)) (.v (.n6 75055140830 2451840))) (.b (.v (.n6
    61202515218 2866560)) (.v (.n5 1152450341 984002 [26918646,62743974,125449638]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47082121462 2866560)) (.v (.n4 13936154 44610
    [42035010,42035010,42035010,42035010,41988354,13808070,41988354,13848486,41988354,42035010,44507928,44507928,44507928,42035010,27425382,41988354,44740963,44740963,44740963,41988354,27009558,42035010,27384786,41988354,27664537,41988354,42035010])))
    (.v (.n6 63597262458 2797440))) (.b (.v (.n6 60080697781 2866576)) (.v (.n5 722933081 1433280
    [125455038,173363190])))) (.b (.b (.v (.n6 57614788675 2866560)) (.v (.n6 75019431327 2797457))) (.b (.v (.n6
    61186861732 2451840)) (.v (.n5 941551745 1397760 [125447478,137391414,173231682])))))
(.b (.b (.b (.v (.n6 49456254928 2866560)) (.v (.n6 68309861261 2866560))) (.b (.v (.n6 61167359072 2866560)) (.v (.n5
    904785845 1432336 [73194918,126942630,173263398])))) (.b (.b (.v (.n6 58811110636 2866592)) (.v (.n6 75199597540
    2866560))) (.b (.v (.n6 61240962855 2866578)) (.v (.n5 1156917807 949440 [62741814,125447478,137391414]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42314022480 2866560)) (.v (.n4 10589892 38130
    ([38208793,38255449,2470267,2516923,38208793,5030082,38208793,38255449,38208793,40719432,40719432,40719432,40719432,41320230,41320230,38208793,38255449,4998982,7131547,38208793,19057503,12750618,12797274,38208793,38255449,38208793,30034698,38208793,38232139,38232139,38232139,38232139]
    ++ [38232139])))) (.v (.n6 62436954665 2866593))) (.b (.v (.n6 58864632275 2451872)) (.v (.n6 75199636622
    2866560)))) (.b (.b (.v (.n6 51775454207 2797440)) (.v (.n6 74980425861 2866560))) (.b (.v (.n6 61167946603
    2866560)) (.v (.n5 940997214 949440 [])))))
(.b (.b (.b (.b (.v (.n6 49438404038 2866560)) (.v (.n4 271188 15000
    ([51148776,51169001,51169001,51169001,51148776,46016406,51148776,46178864,51148776,51169001,45989310,46035881,46222590,51169001,46591253,51148776,46443390,46153359,46791702,51148776,46580778,51169001,46202970,51148776,46754117,51148776,51169001,51148776,45714249,51169001,51148776,29886150]
    ++
    [32218440,51169001,32213495,35025150,45714249,46176669,46176669,51148776,45684854,46155554,51169001,45684854,46155554,29614964,29404890,29591499,31461284]))))
    (.v (.n6 65845325613 2866562))) (.b (.v (.n6 61166264526 2866560)) (.v (.n5 760835619 475202 [])))) (.b (.b (.v (.n6
    58775379405 2866592)) (.v (.n6 75019478121 2866560))) (.b (.v (.n6 61200858825 2866560)) (.v (.n5 1050645529 1225920
    [62743974,125449638,158287902,173263398]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47027179238 2866560)) (.v (.n4 14485410 30750
    [44172726,44078874,44078874,44078874,44172726,26116854,44172726,44126070,44172726,44312694,44312694,44312694,44312694,44078874,44126070,44172726,26582869,28402458,29198305,44172726,29147874,44078874,28866558,44172726,29195185,44172726,44078874])))
    (.v (.n6 63597245285 2797440))) (.b (.v (.n6 58884405855 2866592)) (.v (.n5 670496722 1433282
    [17960694,125636262,173505318])))) (.b (.b (.v (.n6 56364446470 2866560)) (.v (.n6 75019431053 2866560))) (.b (.v
    (.n6 61186857566 2795520)) (.v (.n5 941336321 1155840 [125447478,137391414,173231682,185167158])))))
(.b (.b (.b (.v (.n6 49456246344 2866560)) (.v (.n6 68309810284 2866561))) (.b (.v (.n6 61167088867 2866592)) (.v (.n5
    904236595 1433296 [73194918,126942630,173269878])))) (.b (.b (.v (.n6 58811102170 2866592)) (.v (.n6 75164209668
    2866576))) (.b (.v (.n6 61223137782 2866560)) (.v (.n5 1156371913 1225929 [63537126,126242790,158347518])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742295013 2866560)) (.v (.n4 162921 38130
    ([48846361,47260057,38302065,38395387,48846361,39648834,48846361,47260057,48846361,48884232,48884232,48884232,48884232,48925158,48925158,48846361,47260057,39617734,40116979,48846361,42573177,41630742,41770710,48846361,47260057,48846361,45897738,48846361,1717651,1157874,48846361,47236747]
    ++
    [47236747,47236747,47236747,47236747,48884232,5865895,48884232,48846361,3269655,47260057,1263442,5882301,47260057,1546618,1453306,1499962,3207493,1403410,1450066]))))
    (.v (.n6 63597021619 1968000))) (.b (.v (.n6 58881109770 2451872)) (.v (.n6 75219160867 2866576)))) (.b (.b (.v (.n6
    51777385291 2866561)) (.v (.n6 74982635853 2866560))) (.b (.v (.n6 61168736476 2866560)) (.v (.n5 941032117 949440
    [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49455130748 2866560)) (.v (.n6 68291989506 2866560))) (.b (.v (.n6 61167084444 2866592)) (.v (.n5
    779282235 972488 [63496770,158286822])))) (.b (.b (.v (.n6 58793813486 2797456)) (.v (.n6 75055175145 2866560))) (.b
    (.v (.n6 61202515416 2866560)) (.v (.n5 1153544088 1433281 [62743974,125496294]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49420566284 2866562)) (.v (.n4 170846 38310
    ([50426790,50426790,50426790,50426790,48607176,48566790,48607176,47440801,48607176,50426790,48551250,47440801,48551250,50426790,47440801,48607176,47425321,48566790,47425321,48607176,48566790,50426790,48769680,48607176,49135153,48607176,50426790,48607176,3817441,50426790,48607176,3799801]
    ++
    [48566790,50426790,47440801,48566790,48551250,47425321,48551250,48607176,47509968,47509968,50426790,47509968,47509968,3755305,3768625]))))
    (.v (.n6 63597296261 2797440))) (.b (.v (.n6 61150645099 2451840)) (.v (.n5 742980442 1398721 [])))) (.b (.b (.v
    (.n6 57615088586 2866560)) (.v (.n6 75019444072 2866560))) (.b (.v (.n6 61186878835 2451840)) (.v (.n5 942168660
    1397760 [125447478,137391414,173231682])))))
(.b (.b (.b (.v (.n6 49475221076 2866561)) (.v (.n6 74929087691 2866560))) (.b (.v (.n6 61167363228 2866560)) (.v (.n5
    905575669 1224976 [62749374,158300862])))) (.b (.b (.v (.n6 58863533706 2866594)) (.v (.n6 75199601765 2866560)))
    (.b (.v (.n6 61240996859 2866577)) (.v (.n4 13919781 44400
    [41054994,11195334,41101650,11288646,41054994,41101650,41054994,12355494,41054994,42472155,42472155,42472155,42472155,20743969,21023905,41054994,18751431,41101650,18891399,41054994,41101650,42612123,42612123,41054994,24080521,41054994,34437803,10456439,18750171])))))))))
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 40010214473 2866603)) (.v (.n4 10589762 35490
    [3092886,3245359,3140067,3538570,3239124,4819158,3133412,4812853,3532265,3246059,4959126,4838633,5258537,3431983,9635431,3239824,4952821,4844938,5264842,3425748,9629196,3512790,5239062,3506485,5232757,29921736,29912851,2581320,2572465])))
    (.v (.n6 62436739460 2451872))) (.b (.v (.n6 58864375205 2866593)) (.v (.n6 75199636338 2866560)))) (.b (.b (.v (.n6
    50653345167 2451840)) (.v (.n6 74946960102 2866560))) (.b (.v (.n6 61167942386 2866592)) (.v (.n5 905880132 1398720
    [126201534,138145470,173223222])))))
(.b (.b (.b (.b (.v (.n6 49438395588 2866560)) (.v (.n4 17747092 34830
    [46733401,46733401,46733401,46733401,46873374,46873374,46872254,46872254,46219620,46733401,46873374,46872254,36607224,46733401,46872254,46966186,46966186,46966186,46966186,47149620,47149620,46733401,46873374,46219620,36696086,46219620,46733401,31009704,46872254])))
    (.v (.n6 65844806136 2866560))) (.b (.v (.n6 61166260690 2866560)) (.v (.n5 760831061 438728 [53786022])))) (.b (.b
    (.v (.n6 58775378950 2866592)) (.v (.n6 75019465328 2866560))) (.b (.v (.n6 61200841865 2866560)) (.v (.n5 978419157
    1356480 [125449638,137393574,173231682]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 46955227956 2866560)) (.v (.n4 14477417 34410
    [44525064,44525064,44525064,44525064,44570610,44570610,24041970,25302782,24667938,44525064,44570610,24135282,24854562,44525064,27832656,24039030,25299832,24132342,27847716,24652038,24838662,44525064,44570610,27909278,28322702,35940180,44525064,16811220,44525064,44570610])))
    (.v (.n6 63597245227 2797441))) (.b (.v (.n6 58882208855 2866592)) (.v (.n5 670488142 1220167 [])))) (.b (.b (.v
    (.n6 56345471861 2866560)) (.v (.n6 75019148050 2866560))) (.b (.v (.n6 61168770475 2866560)) (.v (.n5 941057747
    949440 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49455980038 2866560)) (.v (.n6 68309810156 2866560))) (.b (.v (.n6 61167088854 2866593)) (.v (.n5
    888016834 1398721 [17960694,125449638,137393574,173272038])))) (.b (.b (.v (.n6 58811080525 2866592)) (.v (.n6
    75163385845 2866576))) (.b (.v (.n6 61204712416 2866560)) (.v (.n5 1154145338 1433281
    [62743974,125496294,173363190])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44741750443 2866560)) (.v (.n4 14476944 30390
    [42585162,42585162,42585162,42585162,42770496,17673858,42678474,42678474,42770496,42585162,43236696,42678474,43236696,42585162,42678474,42770496,43704906,43704906,43704906,42770496,25775982,42585162,22615104,42770496,45194743,42770496,42585162,42770496,43703616,43703616,43703616])))
    (.v (.n6 62437568472 2866616))) (.b (.v (.n6 58865490611 2797440)) (.v (.n6 75200177158 2866560)))) (.b (.b (.v (.n6
    51777385162 2797440)) (.v (.n6 74981523837 2866560))) (.b (.v (.n6 61168221236 2855072)) (.v (.n5 941019445 949440
    [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49454315186 2866568)) (.v (.n6 68291959669 2866560))) (.b (.v (.n6 61167084435 2866592)) (.v (.n5
    779278402 1398728 [126195954,173263398])))) (.b (.b (.v (.n6 58793538845 2797440)) (.v (.n6 75055149144 2451841)))
    (.b (.v (.n6 61202515229 2866560)) (.v (.n5 1152454695 1225922 [62749374,125455038]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47099972231 2866560)) (.v (.n4 13915557 42180
    [42171498,42171498,42171498,42171498,43341168,43341168,43341518,43341518,43987872,42171498,43341168,43341518,43987872,42171498,43341518,44551624,44551624,44551624,44551624,24610092,24703404,42171498,43341168,24594902,24688214,34379796,42171498,9885396,44551624])))
    (.v (.n6 63597292033 2797440))) (.b (.v (.n6 61131653326 2451840)) (.v (.n5 724044451 1432320 [])))) (.b (.b (.v
    (.n6 57615071686 2866560)) (.v (.n6 75019443805 2866560))) (.b (.v (.n6 61186861798 2795520)) (.v (.n5 941610960
    1384320 [125455038,128441022,173269878])))))
(.b (.b (.b (.v (.n6 49457078596 2866561)) (.v (.n6 74929083466 2866560))) (.b (.v (.n6 61167363026 2866560)) (.v (.n5
    905575140 1225936 [64330278,73714614,158300862])))) (.b (.b (.v (.n6 58862418500 2451872)) (.v (.n6 75199597671
    2855040))) (.b (.v (.n6 61240988408 2866576)) (.v (.n4 11139077 14130
    [39367153,39367153,39367153,39367153,5401585,12308833,39460405,39460405,5634865,39367153,6607326,39460405,7453704,39367153,39460405,42337362,42337362,42337362,42337362,15320868,17514060,39367153,16575150,43442756,43442756,31145142,39367153,39437080,39437080,39437080,39437080]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42385437587 2866560)) (.v (.n4 11705353 30390
    [40768818,10675698,10675638,13528194,40768818,10722294,40768818,10862502,40768818,42864618,42864618,42864618,42864618,21870618,22197210,40768818,18790597,18790527,24258979,40768818,21903519,21868038,21914694,40768818,27466033,40768818,32647434,4793742,4747086,10908978,22850394])))
    (.v (.n6 62436954801 2866592))) (.b (.v (.n6 58864632595 2866592)) (.v (.n6 75200151008 2866560)))) (.b (.b (.v (.n6
    51776827529 2797441)) (.v (.n6 74980708347 2866562))) (.b (.v (.n6 61167946608 2866560)) (.v (.n5 940998003 949440
    [])))))
(.b (.b (.b (.b (.v (.n6 49454018978 2866560)) (.v (.n4 0 44790
    ([48513864,49313251,49313241,50386339,49307016,50806278,49307006,50799973,50380104,49297691,50790738,50796968,49817352,50370799,49810657,49291456,50784433,50784003,49823587,50364564,49804362,50355249,49795542,50349014,49789237,51364740,51355495,47960322,48007128,47953842,47942682,47989428]
    ++
    [47572584,47936202,47563339,47627430,47585604,47576359,47609790,47924552,47971358,47557394,47918072,47548149,47603280,47203266,47190366,47184066,47176261,47175241,47182926,1256186,38646398,38615232,38513130,37731018,38431128,37396976,37665102,37478478,37384086,37673487,37388151,37375261]
    ++
    [37680152,37471813,37401416,37658437,37405481,37591050,37489328,37448077,37637706,38477784,37545474,37452162,39000210,37684337,37737673,37554289,37824330,37777674,40533558,37460977,37414306,37644361,37597705,37482663,37691002,38986890,37392591,37830985,37784329,38484019,38437363,38415948]
    ++
    [40539853,37439262,37575990,38618887,37580170,37541389,38581116,37622646,38462604,38627772,38674518,37629301,38521950,37582645,38420248,37586825,38468839,38422183,38550136,37532574,37720143,38572231,38426483,37726808,38665693,37639796,37593140,38433278,37386306,38541251,37476378,37432962]
    ++
    [37733108,37686437,37403261,38479934,37826420,37543244,37449932,38997560,37779764,40530998,37675952,37443632,37430742,38568576,40521323,37646451,40526533,38599742,37536929,38661918,37722613,38553086,37663002,38587907,38473139,37633481,37769269,37773464,37599795,37820105,37815925,40579554]
    ++
    [37469713,37412086,37458747,37739763,37693102,37552059,38596792,37424137,37377481,37833075,37786419,38486169,38439513,38466904,40537233,38970920,37626826,37528114,37669287,37421917,37434807,38606347,38559691,38981590,38653093,37715958,38968270,37526259,38402918,37762614,38590857,38544201]
    ++
    [37656337,40520238,37766799,37809270,37813450,40567014,40515088,37609676,38578166,38497520,37563020,38449574,38671508,37565110,38405068,38624822,38562676,38455809,38409153,37569675,37711758,37571765,38411303,38506340,38662683,38569281,38553791,37616331,38503330,37517444,37705093,38615937]
    ++
    [38655988,38494510,38634563,38647103,38643448,37709658,348417,691209,40504268,37756314,38457959,37611766,38451724,37524029,37618421,38609332,37702993,37515214,38600447,37758414,38637513,37805045,40507943,40558194,40510563,37802955,40555434,40549129,40501708,37751749,37749649,184718]
    ++
    [138102,37796300,37798390,40551529,90006,44550,276990,231024,184368,44180,697584,137612,86996,231374,650928,274430,697934,644203,744240,744590,602932,1857709,224649,37875,1864374,737865,177993,38245,690859,131437,81181,737515]
    ++
    [265545,268165,224299,177643,130947,78171,556476,369832,323176,416308,3216318,626143,1207380,836232,463144,26110,1254036,818872,304766,814087,1412225,1896340,680224,167008,1458881,1196500,398978,301761,20545,2078594,68581,4565497]
    ++
    [1489261,4745826,4585373,3205623,1480446,1433790,4605858,4559202,3345591,1667070,1620414,4699170,357302,26850,826987,5445696,77406,310646,673499,823332,632868,1442605,3352256,360947,19805,1675885,1629229,314291,160283,1187255,809627,547591]
    ++
    [3212288,593687,1198135,389733,295881,407063,1244791,3207493,1403410,454259,1887095,120462,1243156,4579078,4752121,4705465,4612153,2069349,1450066,726880,213664,5451931,585602,5726442,113797,2218562,1942996,5679786,535051,15709386,15662730,12211311]
    ++
    [19302078,15716041,1233911,5688601,720155,543936,206939,5735257,1933751,576357,12220136,15669385,366892,320236,19308373,2209317,600712,414088,834002,460744,553526,1209530,249635,3341406,119482,52971,1478276,1425245,608433,292236,8410,805972]
    ++
    [798957,2475,1471901,3201438,1431620,286291,386088,4608368,4561712,3207793,148948,4601273,1881160,1181320,662164,2065704,1414395,4748336,1664900,1618244,332947,4701680,3347761,1907220,1429585,5448206,1953876,71386,1476241,1956026,1909370,2235892]
    ++
    [2095924,445634,258520,351422,3202998,726180,263670,338892,2093704,1461051,538036,58786,2233672,166308,432744,245140,403418,2083034,1192200,679524,450614,1892040,1846734,212964,2375665,2329009,590042,238875,141873,2223002,1938696,1238856]
    ++
    [1169925,655089,2058679,1869765,379063,1821939,2316109,2364620,2317964,426259,5676061,1616209,2362765,5722717,1662865,1611869,2056459,1627059,1200285,2358320,5441051,4694585,1658525,2311664,4741241,7960280,7966580,7913624,824757,1440435,295176,8780]
    ++
    [1246941,808202,615158,341832,61796,1487091,655439,404843,2105,3214458,796727,1673715,3354426,1172075,376843,283351,142223,311351,1871915,3194773,1416430,591467,4614663,4568007,1463086,4754631,4707975,4594978,580797,159583,3337066,544641]
    ++
    [358007,5454441,3187028,451499,1182955,672799,12207106,1840069,2320194,441729,254845,394173,2073789,1882795,1229611,719455,2366850,206239,1828604,1179170,148598,2213757,1929451,661814,388308,247700,2067924,1879010,435144,1946781,1405580,2373435]
    ++
    [2326779,1900125,1420770,3194173,1944631,1897975,62561,563467,5434816,2084459,4589958,112817,436389,342537,1467426,2226647,2086679,4549597,3178203,529151,4596253,4543302,49961,15654325,4689565,4582863,15700981,4736221,423499,330007,236255,1452236]
    ++
    [3330401,5667246,5436031,4576568,2224427,1607394,19293313,5713902,1654050,2307294,2353950,5429796,15647670,4683270,12198281,15694326,4729926,3334741,1603054,19287018,4688290,101842,1227976,2349495,7973235,7926579,2302839,4734946,1649710,572712,195604,7953615]
    ++
    [708820,5723492,95667,2205672,1927816,5676836,519561,15711476,15664820,12209161,19304168,15658505,1916421,1216581,701745,525496,565687,188529,12202806,5670161,2198647,5716817,5685651,102332,15705161,19297493,702095,528446,12217986,1218731,5732307,188879]
    ++
    [2347650,2300994,2207892,195254,15718131,15671475,1918571,19310463,2196427,1225826,708470,574932,1925666,19291198,5661346,516611,95177,15651850,12193981,1601019,15698506,5708002,5660571,7945230,4678685,1645505,3326216,1598849,2345430,2298774,7898574,4725341]
    ++
    [5425151,7964490,15643445,5657621,12191926,3324046,5704277,12189776,1647675,15690101,19282433,5707227,1636690,5651756,15688011,5422641,15641355,4676175,4722831,19280343,7943130,7949430,7896474,1592204,2289949,12183101,3317381,2292169,3319551,1590034,7924489,5418916]
    ++
    [4672390,7971145,15634700,15636790,7938565,4719046,2336605,12180951,5648806,15683446,5695462,19276138,4669880,5698412,7909429,19274048,5416406,1638860,7956085,15681356,4716536,2338825,7936465]))))
    (.v (.n6 67114984783 2797440))) (.b (.v (.n6 61166264914 2866560)) (.v (.n5 760844138 1433282 [])))) (.b (.b (.v
    (.n6 58793221450 2451872)) (.v (.n6 75037882231 2451840))) (.b (.v (.n6 61202514965 2866560)) (.v (.n5 1149678741
    984000 [62743974,125449638]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062610603 2866560)) (.v (.n4 11705356 21870
    [39966366,39966366,39966366,39966366,6980754,18458040,40339544,40339544,8014296,39966366,7214034,40339544,8153544,39966366,40339544,16449737,16729673,24052930,27710358,21675234,25494036,39966366,23386926,24425348,24565316,32828088,39966366,4181304])))
    (.v (.n6 63597245297 2797440))) (.b (.v (.n6 60080156918 2866576)) (.v (.n5 688334611 487698 [71701926])))) (.b (.b
    (.v (.n6 56417998542 2451840)) (.v (.n6 75019431132 2451840))) (.b (.v (.n6 61186861141 2866594)) (.v (.n5 941337182
    1155840 [125447478,137391414])))))
(.b (.b (.b (.v (.n6 49456254460 2866560)) (.v (.n6 68309840133 2866560))) (.b (.v (.n6 61167359059 2866561)) (.v (.n5
    904511235 1220176 [62796030,158300862])))) (.b (.b (.v (.n6 58811106343 2866592)) (.v (.n6 75164450030 2866576)))
    (.b (.v (.n6 61240747585 2451856)) (.v (.n5 1156916944 949440 [62741814,125494134,137391414])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44743406787 2866560)) (.v (.n4 14477807 30390
    [43378314,43378314,43378314,43378314,43563648,19769088,43518282,43518282,43563648,43378314,43609944,43518282,43609944,43378314,43518282,43563648,43938186,43938186,43938186,43563648,26009262,43378314,22782288,43563648,45168823,43563648,43378314,21075456,21122112])))
    (.v (.n6 63597021635 1968000))) (.b (.v (.n6 58881384855 2866594)) (.v (.n6 75237019157 2797440)))) (.b (.b (.v (.n6
    53009619154 2797473)) (.v (.n6 74982640147 2866560))) (.b (.v (.n6 61168753576 2866561)) (.v (.n5 941036293 1419840
    [])))))
(.b (.b (.b (.v (.n6 49455971523 2866560)) (.v (.n6 68292576779 2866568))) (.b (.v (.n6 61167088466 2866595)) (.v (.n5
    815532713 965760 [62743974,158286822])))) (.b (.b (.v (.n6 58811076235 2866592)) (.v (.n6 75162836527 2866576))) (.b
    (.v (.n6 61202815535 2440320)) (.v (.n5 1153549359 1433285 [62790630,125496294]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49436172898 2866562)) (.v (.n4 14476881 29670
    [15845514,15985482,18753776,18940400,15992497,20007013,16134565,17160997,16785649,16123170,17149602,19864950,20284854,16778634,20278369,18729401,19995618,25033956,25285081,18916025,25260726,24133452,25206510,24127507,25200625,35348262,35354197])))
    (.v (.n6 65843128402 2866560))) (.b (.v (.n6 61165144840 2866560)) (.v (.n5 760547986 984016
    [73194918,179943846])))) (.b (.b (.v (.n6 58775087686 2866592)) (.v (.n6 75019447965 2866560))) (.b (.v (.n6
    61186887286 2866592)) (.v (.n5 960568525 1356481 [125496294,137393574,173651586])))))
(.b (.b (.b (.v (.n6 50653332494 2451840)) (.v (.n6 74929092562 2866560))) (.b (.v (.n6 61167363480 2866560)) (.v (.n5
    905605508 1398720 [125449638,173225382])))) (.b (.b (.v (.n6 58863534230 2866595)) (.v (.n6 75199619394 2866560)))
    (.b (.v (.n6 62436452146 2451873)) (.v (.n4 10010341 43710
    [37929277,37929277,37929277,37929277,2050818,2144130,39048601,39048601,5123774,37929277,10347086,39048601,10673678,37929277,39048601,39046021,39046021,39046021,39046021,5108224,7020760,37929277,17976720,40737973,40737973,29250366,37929277,9112980,14967740,3727644]))))))))))

private def k3Tree11 : BinTree K3Node :=
  (.b
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 40009103237 2866560)) (.v (.n4 111361 23010
    ([47671896,47718577,47767008,47820529,47671896,47767008,47671896,47718577,47671896,47717717,47717717,47717717,47717717,47851530,47851530,47671896,47718577,47767008,47820529,47671896,47767008,47789429,47789429,47671896,47718577,47671896,47904666,47671896,37269793,37269793,47671896,38898978]
    ++
    [47767008,38898978,38898978,47767008,47717717,37269793,47717717,47671896,38917004,47718577,38917004,38917004,47718577,780546,3720709,2787114,2647261]))))
    (.v (.n6 62436739452 2451872))) (.b (.v (.n6 58864357910 2866593)) (.v (.n6 75199632117 2866576)))) (.b (.b (.v (.n6
    50653345036 2451840)) (.v (.n6 74946942995 2866560))) (.b (.v (.n6 61167942379 2866592)) (.v (.n5 905850164 1156808
    [126196134,138140070,173269878])))))
(.b (.b (.b (.b (.v (.n6 49438391364 2866564)) (.v (.n4 17746834 20580
    [46412184,46412184,46412184,46412184,46015716,34423392,46505496,46505496,46015716,46412184,33667806,46505496,34094280,46412184,46505496,46813668,46813668,46813668,46813668,46015716,36129804,46412184,35612328,47031398,47031398,46015716,46412184,30759194,35332392])))
    (.v (.n6 65844776296 2866560))) (.b (.v (.n6 61166260630 2866560)) (.v (.n5 760831058 1433280 [180042558])))) (.b
    (.b (.v (.n6 58775375180 2866592)) (.v (.n6 75019448290 2866560))) (.b (.v (.n6 61186916844 2866593)) (.v (.n5
    978419150 1356481 [125496294,137393574,173278338]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 44743415094 2866561)) (.v (.n4 17747088 44790
    [46560817,46560817,46560817,46560817,46233120,33963702,46233120,33916981,46233120,46560817,36108798,36109838,36569928,46560817,36562333,46933795,46933795,46933795,46933795,46233120,36807378,46560817,37179336,46233120,36664645,46233120,46560817])))
    (.v (.n6 63597245217 2797440))) (.b (.v (.n6 58882208669 2866592)) (.v (.n5 670483852 1433284 [17960694])))) (.b (.b
    (.v (.n6 53009627798 2451840)) (.v (.n6 75001580638 2866560))) (.b (.v (.n6 61168770469 2866560)) (.v (.n5 941057478
    949440 [125455938,138877926])))))
(.b (.b (.b (.v (.n6 49455976073 2866560)) (.v (.n6 68309809961 2866560))) (.b (.v (.n6 61167088665 2866593)) (.v (.n5
    866853670 972483 [62935998,86624286,158300862])))) (.b (.b (.v (.n6 58811080395 2451872)) (.v (.n6 75163385780
    2866576))) (.b (.v (.n6 61204463285 2866560)) (.v (.n5 1154145291 1433280 [63495870,125828286])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44741749924 2866561)) (.v (.n4 12254602 43080
    [41191707,41191707,41191707,41191707,14507730,14551146,17400387,17820291,21592962,41191707,18983466,20942948,25465440,41191707,28317216,43291947,43291947,43291947,43291947,22343418,22390074,41191707,21990186,25700055,26166615,33866730,41191707])))
    (.v (.n6 62436997185 2866592))) (.b (.v (.n6 58865490607 2797440)) (.v (.n6 75200151593 2866560)))) (.b (.b (.v (.n6
    51777381069 2866560)) (.v (.n6 74980983820 2866560))) (.b (.v (.n6 61168221233 2855072)) (.v (.n5 941019394 949448
    [53777382])))))
(.b (.b (.b (.v (.n6 49454036406 2866561)) (.v (.n6 68291959539 2866560))) (.b (.v (.n6 61167084306 1898896)) (.v (.n5
    760878132 1433280 [126201534,173316534])))) (.b (.b (.v (.n6 58793230238 2451872)) (.v (.n6 75055141029 2797441)))
    (.b (.v (.n6 61202515227 2797441)) (.v (.n5 1152450471 984003 [26918646,62743974,125496294]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47099963846 2866560)) (.v (.n4 10023601 29640
    [38800266,38800266,38800266,38800266,4134858,15426120,39499676,39499676,7821192,38800266,4228050,39499676,7867128,38800266,39499676,11411034,11457870,19159210,22518457,13043994,23308404,38800266,21907254,13041404,13088240,29329608,38800266,4276086])))
    (.v (.n6 63597279358 2797440))) (.b (.v (.n6 61131653195 2451840)) (.v (.n5 724035871 1433284 [17960694])))) (.b (.b
    (.v (.n6 57614797124 2866561)) (.v (.n6 75019435615 2866564))) (.b (.v (.n6 61186861795 2451840)) (.v (.n5 941606734
    1397760 [125455938,137399874,173231682])))))
(.b (.b (.b (.v (.n6 49457074447 2866560)) (.v (.n6 74909297986 2866560))) (.b (.v (.n6 61167362764 2866560)) (.v (.n5
    904786121 1432336 [])))) (.b (.b (.v (.n6 58847914603 2866592)) (.v (.n6 75199597667 2855041))) (.b (.v (.n6
    61240962915 2866576)) (.v (.n4 10315138 34830
    [8247066,8334433,9096049,9375985,8340378,10262269,8339948,8480821,8434225,8333573,8473746,8473316,8666645,8427210,8660060,9071754,10238334,15045102,15486361,9351690,15465006,9344885,10557761,9336140,10549376,29470116,29473771,2596790,4369308]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42314043801 2866560)) (.v (.n4 13931920 43710
    [41610321,41610321,41610321,41610321,19080373,19173685,12590259,12683601,22246496,41610321,22905150,23884856,26258912,41610321,24291805,41749929,41749929,41749929,41749929,22230946,22530322,41610321,28055316,13677063,13896657,34708548,41610321,41749719,41749719,41749719,41610321,41749719])))
    (.v (.n6 62436954736 2866592))) (.b (.v (.n6 58864632405 2451872)) (.v (.n6 75199657471 2866560)))) (.b (.b (.v (.n6
    51775454339 2797440)) (.v (.n6 74980704898 2866561))) (.b (.v (.n6 61167946606 2866560)) (.v (.n5 940997540 949441
    [])))))
(.b (.b (.b (.b (.v (.n6 49438404233 2866562)) (.v (.n4 271714 35490
    ([51150036,51262398,51262398,51262398,51150036,46063062,51150036,46420244,51150036,51262398,46060842,46109228,46549272,51262398,46731576,51150036,46402174,46106703,46744506,51150036,46534122,51262398,46249686,51150036,46663190,51150036,51262398,51150036,45720624,51262398,51150036,45702564]
    ++
    [45702564,51262398,46396919,46396919,45720624,46409949,46409949,51150036,29262302,30574610,51262398,34251189,35239440]))))
    (.v (.n6 65882176261 2866576))) (.b (.v (.n6 61166264854 2866560)) (.v (.n5 760844006 1433280 [])))) (.b (.b (.v
    (.n6 58775396642 2866592)) (.v (.n6 75019478131 2866560))) (.b (.v (.n6 61201965774 2866560)) (.v (.n5 1050920158
    1433280 [62743974,125449638,137393574,158300862,173231832]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062331623 2866560)) (.v (.n4 2632 42390
    ([49265785,49265785,49265785,49265785,49639038,49639038,49640078,49640078,49780056,49265785,49639038,49640078,49780056,49265785,49640078,49637488,49637488,49637488,49637488,49404228,49357212,49265785,49639038,49401638,49354982,49451844,49265785,49498500,49498500,49265785,40213896,40260732]
    ++
    [40307208,49265785,49640078,49640078,49498500,49637488,49637488,40211666,40258322,40304978,49265785,49639038,49639038,7088196,4801912,7086026,10587266,4799812,10585176,7552466,7181508,49498500,4755256,49639038,5455106,9234362,9232212,5595194,7179338,12733562,7554876,7508200]
    ++
    [5593044,5453016,49498500,4753156,49640078,49637488,49637488,22837164,21783876,7505800,12731412,21780926,22821974]))))
    (.v (.n6 63597245294 2797440))) (.b (.v (.n6 58902548084 2866593)) (.v (.n5 688334546 949458
    [53792502,107540214])))) (.b (.b (.v (.n6 56382297292 2797441)) (.v (.n6 75019431067 2451840))) (.b (.v (.n6
    61186857572 2795520)) (.v (.n5 941336335 1135680 [125455038,128441022])))))
(.b (.b (.b (.v (.n6 49456250638 2866562)) (.v (.n6 68309810296 2866560))) (.b (.v (.n6 61167105836 2866592)) (.v (.n5
    904511219 1220177 [64283622,158300862])))) (.b (.b (.v (.n6 58811106339 2866592)) (.v (.n6 75164209736 2866576)))
    (.b (.v (.n6 61240747577 2451856)) (.v (.n5 1156916873 949441 [62736054,125441718])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742299370 2866560)) (.v (.n4 14485409 36120
    [44820480,44820480,44820480,44820480,25598238,26451006,45053720,45053720,27143281,44820480,26064768,45053720,27323400,44820480,45053720,45193398,45193398,45193398,45193398,28487220,29016636,44820480,29032872,28484630,28536776,36748452,44820480])))
    (.v (.n6 63597021631 2797440))) (.b (.v (.n6 58881384265 2866592)) (.v (.n6 75219168533 2866576)))) (.b (.b (.v (.n6
    51777385296 2866560)) (.v (.n6 74982640019 2866561))) (.b (.v (.n6 61168753569 2866560)) (.v (.n5 941032132 949440
    [125455938,138877926])))))
(.b (.b (.b (.v (.n6 49455139198 2866560)) (.v (.n6 68291993736 2866560))) (.b (.v (.n6 61167088141 2866594)) (.v (.n5
    796549217 1432321 [125449638,173356710])))) (.b (.b (.v (.n6 58811076105 2866594)) (.v (.n6 75055175159 2866561)))
    (.b (.v (.n6 61202515492 2866560)) (.v (.n5 1153544614 1433283 [62790630,125496294]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49435623525 2866560)) (.v (.n4 12254474 12840
    [41082845,41082845,41082845,41082845,14398878,17016384,42396888,42396888,15383064,41082845,14445534,42396888,17435928,41082845,42396888,43177170,43177170,43177170,43177170,18542802,24932004,41082845,17695254,44885192,44885192,33605040,41082845,6404592,17135382])))
    (.v (.n6 63597862408 2797440))) (.b (.v (.n6 61164870274 2866561)) (.v (.n5 742980639 475201 [156202422])))) (.b (.b
    (.v (.n6 58775079236 2866592)) (.v (.n6 75019447960 2866560))) (.b (.v (.n6 61186887283 2866592)) (.v (.n5 960560867
    1420800 [125449638,173263398])))))
(.b (.b (.b (.v (.n6 50653327942 2451840)) (.v (.n6 74929088207 2866560))) (.b (.v (.n6 61167363294 2866560)) (.v (.n5
    905592820 1225938 [64236966,73527990,158300862])))) (.b (.b (.v (.n6 58863534039 2451872)) (.v (.n6 75199601896
    2451840))) (.b (.v (.n6 61259430519 2866568)) (.v (.n4 170913 38310
    ([47254177,47254177,47254177,47254177,47300808,47400375,47300808,47440741,47300808,47254177,47384825,47440741,47384825,47254177,47440741,47300808,47491497,47400375,47491497,47300808,47400375,47254177,47323344,47300808,47315569,47300808,47254177,47300808,4004065,47254177,47300808,9593490]
    ++
    [47400375,47254177,47440741,47400375,47384825,47491497,47384825,47300808,47529398,47529398,47254177,47529398,47529398,4647929,1995702,8574198,3955249,4507961,4608368,4561712,4601273]))))))))))
  (.b
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42294249480 2866560)) (.v (.n4 10589763 34410
    [8757702,9188931,8831574,9468867,8805438,9018198,8897670,10448583,8990982,8831514,9018138,9599765,9690942,9453317,10759625,9115830,15091818,10282410,15530427,9395766,10609002,8924886,9298134,13999310,19416296,29968212,31620222,4473435])))
    (.v (.n6 62436954397 2866592))) (.b (.v (.n6 58864628447 2866592)) (.v (.n6 75199636345 2866560)))) (.b (.b (.v (.n6
    50653370781 2797456)) (.v (.n6 74980399918 2866562))) (.b (.v (.n6 61167946545 2866560)) (.v (.n5 924310042 1433288
    [126196134,173216742])))))
(.b (.b (.b (.b (.v (.n6 49438403973 2866560)) (.v (.n4 17790337 38310
    [46787592,46734311,46734311,46734311,46787592,34843266,46787592,34890342,46787592,47111984,47111984,47111984,47111984,46734311,36886945,46787592,37030153,37036233,37136035,46787592,37206687,46734311,36938391,46787592,37097545,46787592,46734311])))
    (.v (.n6 65845325540 2866560))) (.b (.v (.n6 61166264264 2866560)) (.v (.n5 760831198 1433280
    [147944310,179935926])))) (.b (.b (.v (.n6 58775379211 2866592)) (.v (.n6 75019465453 2866560))) (.b (.v (.n6
    61200854601 2866560)) (.v (.n5 1050645525 1433281 [62743974,125449638,158287902,173217822]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47027166233 2797461)) (.v (.n4 222722 35490
    ([49515606,49515606,49515606,49515606,49562262,49562262,43777458,44897232,44170146,49515606,49562262,43824114,44310114,49515606,45235344,43774518,44894292,43821354,45250434,44154246,44294394,49515606,49562262,45125342,45265310,46857684,49515606,19517448,19657416,49515606,19514508,19654476]
    ++
    [19701132,49515606,25112273,25254426,19704072,25114503,25252326,14898504,16811220,17837652,49515606,49562262,49562262,16344840,16341900]))))
    (.v (.n6 63597245229 2797441))) (.b (.v (.n6 58882483294 2866592)) (.v (.n5 670488272 1225926 [27291894])))) (.b (.b
    (.v (.n6 56345484341 2866560)) (.v (.n6 75019173328 2866560))) (.b (.v (.n6 61168770485 2866560)) (.v (.n5 941336270
    1397760 [114258678,126202614,138146550])))))
(.b (.b (.b (.v (.n6 49456242118 2866564)) (.v (.n6 68309810221 2866561))) (.b (.v (.n6 61167088856 2866592)) (.v (.n5
    904232370 1433296 [73341366,126942630,173971878])))) (.b (.b (.v (.n6 58811080922 2451872)) (.v (.n6 75164174808
    2866577))) (.b (.v (.n6 61204712423 2866560)) (.v (.n5 1154145356 1433280 [62743974,125449638,173456502])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44742029372 2866560)) (.v (.n4 13911331 44550
    [10028754,10122066,10075410,10168722,11055366,11102022,10033325,12262152,11748576,11012921,19022492,11059577,19115804,16540484,17613572,10079981,18620564,12232247,18704775,16538619,17611707,11719391,19096359,10126637,18667220,34240008,34204343])))
    (.v (.n6 63596747272 2855040))) (.b (.v (.n6 58880260675 2866592)) (.v (.n6 75200206735 2866560)))) (.b (.b (.v (.n6
    51777385226 2866561)) (.v (.n6 74981537353 2866560))) (.b (.v (.n6 61168732251 2866560)) (.v (.n5 941032066 949448
    [71708406])))))
(.b (.b (.b (.v (.n6 49454864436 2866560)) (.v (.n6 68291976834 2866561))) (.b (.v (.n6 61167084440 2866593)) (.v (.n5
    779282227 1398729 [108286710,126242790,173651586])))) (.b (.b (.v (.n6 58793813414 2797456)) (.v (.n6 75055149658
    2451840))) (.b (.v (.n6 61202515294 2866560)) (.v (.n5 1153029880 1433280 [62749374,125455038]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 48260250179 2866560)) (.v (.n4 2372 44760
    ([50339778,50339778,50339778,50339778,49919874,49966470,49919444,49966100,49873368,50339778,50013336,50013326,49400328,50339778,49672664,49264530,49264530,49264530,49264530,50057412,50103738,50339778,49657194,50054822,50101568,50151684,50339778,50199960,50199960,50339778,39887574,39934230]
    ++
    [40027542,50339778,43108273,43154929,50199960,49264530,49264530,39884564,39931220,40024532,50339778,43107783,43151259,5175840,3028904,5173310,9374120,3026754,9371970,11661744,50339778,3402912,3356256,5222496,9282438,9235782,11615088,13194882,13148226,50199960,2982248,9982333]
    ++
    [6201942,6155281,50339778,16281073,16327729,5219966,3400382,3353726,11662094,11615438,50339778,13195232,9282068,9235412,13148576,50199960,2980098,9981843,13973094,50339778,6152271,6198932,16327239,16280583,13957604]))))
    (.v (.n6 63597296258 2797440))) (.b (.v (.n6 61131661646 2451840)) (.v (.n5 742465318 1433280 [])))) (.b (.b (.v
    (.n6 57615076243 2866564)) (.v (.n6 75019443938 2866560))) (.b (.v (.n6 61186861804 2451840)) (.v (.n5 942168644
    1397761 [125449638,137393574,173278338])))))
(.b (.b (.b (.v (.n6 49457078666 2866561)) (.v (.n6 74929083978 2866560))) (.b (.v (.n6 61167363219 2866561)) (.v (.n5
    905575405 1225936 [62749374,158300862])))) (.b (.b (.v (.n6 58863533640 2866594)) (.v (.n6 75199601433 2866560)))
    (.b (.v (.n6 61240988410 2866576)) (.v (.n4 11705293 44370
    [5969667,6062994,6016323,6296259,6856326,6902982,7362657,7415768,7642953,14084586,18286896,18753446,20193312,24058560,25083877,14594697,16140825,14614803,16654041,16491963,17565051,14151603,19746963,23755299,23988584,32516946,33450051]))))))))
  (.b
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 42385986902 2866560)) (.v (.n4 2369 44760
    ([48028884,48128461,48112911,48193602,48122166,48100230,48106616,48093925,48187297,48221743,48262134,48246584,48325105,48361711,48406657,48215508,48268429,48252879,48331410,48355476,48400362,48346161,48393687,48339926,48387392,48472068,48462823,48007128,48007128,48007128,37305169,37865056]
    ++
    [39221140,37298514,39211895,42914994,48007128,48007128,48007128,37287099,37846996,39205960,37280444,39196715,42891714,1382929,1374114,1367739,8235841,1358924,8229546,48007128,48007128,841853,48007128,797357,48007128,48007128,2727183,981881,48007128,48007128,48007128,2973423]
    ++
    [2736008,848158,48007128,48007128,803662,988186,48007128,2982248,2677062,1324218,3836992,48007128,48007128,1330873,2683357,3830267,48007128,48007128,48007128,810677,48007128,999581,859493,48007128,48007128,2712073,2971273,48007128,48007128,816982,865798,2720898]
    ++
    [48007128,1005886,48007128,48007128,2980098,2663672,3849532,48007128,1311188,48007128,2669967,1317843,48007128,48007128,3842807,650928,644203,836232,826987,834002,824757]))))
    (.v (.n6 62436971831 2866592))) (.b (.v (.n6 58864632855 2866592)) (.v (.n6 75200151268 2866560)))) (.b (.b (.v (.n6
    51777376779 2313601)) (.v (.n6 74980708870 2451840))) (.b (.v (.n6 61168216945 2795568)) (.v (.n5 940998069 1155840
    [125441718,128427702,137393544,140370918])))))
(.b (.b (.b (.v (.n6 49454027884 2866561)) (.v (.n6 67149519671 2866560))) (.b (.v (.n6 61166556580 2866560)) (.v (.n5
    760848025 658568 [126196134,138140070])))) (.b (.b (.v (.n6 58793229771 2797440)) (.v (.n6 75055140818 2451840)))
    (.b (.v (.n6 61202515033 2866560)) (.v (.n5 1152437861 984002 [62743974,125449638]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 47062888810 2866562)) (.v (.n4 14477222 36120
    [43325898,43325898,43325898,43325898,18458250,24991680,43886310,43886310,22151094,43325898,18598218,43886310,22710966,43325898,43886310,22934406,23028258,25359448,27803670,23487798,26660436,43325898,25953006,28204694,28251440,35768676,43325898,15473856])))
    (.v (.n6 63597245428 2855040))) (.b (.v (.n6 60080156983 2866576)) (.v (.n5 722383831 1220160 [])))) (.b (.b (.v
    (.n6 56454798294 2866560)) (.v (.n6 75019431262 2451840))) (.b (.v (.n6 61186861407 2451840)) (.v (.n5 941551665
    1397760 [125455938,137424750,173231682])))))
(.b (.b (.b (.v (.n6 49456254599 2866560)) (.v (.n6 68309861258 2866560))) (.b (.v (.n6 61167359069 2866560)) (.v (.n5
    904785787 1432337 [])))) (.b (.b (.v (.n6 58811110570 2313600)) (.v (.n6 75199597143 2866561))) (.b (.v (.n6
    61240962525 2866576)) (.v (.n5 1156917222 949440 [62741814,125447478,137391414])))))))
  (.b
  (.b
(.b (.b (.b (.b (.v (.n6 44743410869 2866561)) (.v (.n4 214337 44790
    ([49033410,49033410,49033410,49033410,48940248,41848326,48940248,49126902,48940248,49033410,49172408,49172408,49172408,49033410,49066141,48940248,49126902,49214854,49214854,48940248,44272233,49033410,45038235,48940248,49126902,48940248,49033410,48940248,11802072,49033410,48940248,43385779]
    ++
    [43527037,49033410,43385779,43527037,49172408,49214854,49172408,48940248,14129307,49126902,49033410,23927337,49126902,12548598,11661744,11615088,13942858]))))
    (.v (.n6 63597022352 2797440))) (.b (.v (.n6 58881951207 2866592)) (.v (.n5 650697986 984002 [26918646])))) (.b (.b
    (.v (.n6 53009627407 2451840)) (.v (.n6 74982647622 2866560))) (.b (.v (.n6 61168762025 2866560)) (.v (.n5 941036357
    1419840 [125455038,173263398])))))
(.b (.b (.b (.v (.n6 49455971653 2866560)) (.v (.n6 68293126025 2866561))) (.b (.v (.n6 61167088531 2451840)) (.v (.n5
    815532729 717120 [62743794,158286822])))) (.b (.b (.v (.n6 58811076625 2866594)) (.v (.n6 75163111103 2451856))) (.b
    (.v (.n6 61203064414 2866560)) (.v (.n5 1153561514 1433283 [62743974,125496294,173371650]))))))
  (.b
(.b (.b (.b (.b (.v (.n6 49437854788 2866560)) (.v (.n4 170978 38310
    ([47440806,47440806,47440806,47440806,48560520,50566368,48560520,50613414,48560520,47440806,50563848,50613414,50563848,47440806,50613414,48560520,50643690,50566368,50643690,48560520,50566368,47440806,50682576,48560520,50488177,48560520,47440806,48560520,4097377,47440806,48560520,10206618]
    ++
    [50566368,47440806,50613414,50566368,50563848,50643690,50563848,48560520,50635920,50635920,47440806,50635920,50635920,4655024,8620854,4048561,50635920]))))
    (.v (.n6 65843128536 2866560))) (.b (.v (.n6 61165161667 2866560)) (.v (.n5 760573336 984016
    [64236966,73194918,159041958])))) (.b (.b (.v (.n6 58775104586 2866592)) (.v (.n6 75019448160 2866560))) (.b (.v
    (.n6 61186895721 2866592)) (.v (.n5 960568531 1356480 [125449638,137393574,173604930])))))
(.b (.b (.b (.v (.n6 50653336718 2451840)) (.v (.n6 74929096787 2866560))) (.b (.v (.n6 61167380445 2866560)) (.v (.n5
    905609725 1398720 [125449638,173263398])))) (.b (.b (.v (.n6 58864357650 2451872)) (.v (.n6 75199619446 2866560)))
    (.b (.v (.n6 62436456367 2866592)) (.v (.n4 11109353 36120
    ([39314017,39314017,39314017,39314017,39412949,39412949,39412889,39412889,39599573,39314017,39412949,39412889,39599573,39314017,39412889,42297481,42297481,42297481,42297481,15743742,18498156,39314017,39412949,15728192,17874368,30450432,39314017,39315097,39315097,39314017,39315097,42297481]
    ++ [42297481])))))))))))

private def k3Tree : BinTree K3Node :=
  .b (.b k3Tree00 k3Tree01) (.b k3Tree10 k3Tree11)

private def k3RootId : ℕ := 1101


/-! ## Bitmasks, permutations, and `p₀` feasibility -/

private def bit6 (m : ℕ) : ℕ → ℕ
  | 0 => m % 2
  | 1 => (m / 2) % 2
  | 2 => (m / 4) % 2
  | 3 => (m / 8) % 2
  | 4 => (m / 16) % 2
  | _ => (m / 32) % 2

private theorem bit6_lt_two (m i : ℕ) : bit6 m i < 2 := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp only [bit6] <;> omega

private def maskBits (m : ℕ) : Fin 6 → Bool :=
  fun i => decide (bit6 m i.1 = 1)

private def bitsToMask (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0) +
  2 * (if f 1 then 1 else 0) +
  4 * (if f 2 then 1 else 0) +
  8 * (if f 3 then 1 else 0) +
  16 * (if f 4 then 1 else 0) +
  32 * (if f 5 then 1 else 0)

private theorem bitsToMask_lt (f : Fin 6 → Bool) : bitsToMask f < 64 := by
  let b0 := if f 0 then 1 else 0
  let b1 := if f 1 then 1 else 0
  let b2 := if f 2 then 1 else 0
  let b3 := if f 3 then 1 else 0
  let b4 := if f 4 then 1 else 0
  let b5 := if f 5 then 1 else 0
  have h0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have h1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have h2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have h3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have h4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have h5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  change b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 < 64
  omega

private theorem decide_eq_one_congr {a b : ℕ} (h : a = b) :
    decide (a = 1) = decide (b = 1) := by
  subst h; rfl

private theorem maskBits_bitsToMask (f : Fin 6 → Bool) : maskBits (bitsToMask f) = f := by
  funext i
  let b0 := if f 0 then 1 else 0
  let b1 := if f 1 then 1 else 0
  let b2 := if f 2 then 1 else 0
  let b3 := if f 3 then 1 else 0
  let b4 := if f 4 then 1 else 0
  let b5 := if f 5 then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  have hbt : ∀ c : Bool, decide ((if c then 1 else 0) = 1) = c := by
    intro c; cases c <;> decide
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 0 = b0 by
      change (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) % 2 = b0; omega)).trans (hbt (f 0))
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 1 = b1 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 2) % 2 = b1; omega)).trans (hbt (f 1))
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 2 = b2 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 4) % 2 = b2; omega)).trans (hbt (f 2))
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 3 = b3 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 8) % 2 = b3; omega)).trans (hbt (f 3))
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 4 = b4 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 16) % 2 = b4; omega)).trans (hbt (f 4))
  · exact (decide_eq_one_congr (show bit6 (bitsToMask f) 5 = b5 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 32) % 2 = b5; omega)).trans (hbt (f 5))

private theorem mask_reconstruct_fin :
    ∀ m : Fin 64,
      bit6 m.1 0 + 2 * bit6 m.1 1 + 4 * bit6 m.1 2 +
        8 * bit6 m.1 3 + 16 * bit6 m.1 4 + 32 * bit6 m.1 5 = m.1 := by decide

private theorem eq_of_maskBits_eq {m n : ℕ} (hm : m < 64) (hn : n < 64)
    (h : maskBits m = maskBits n) : m = n := by
  have hbit : ∀ i : Fin 6, bit6 m i.1 = bit6 n i.1 := by
    intro i
    have hi := congrFun h i
    dsimp [maskBits] at hi
    have hm2 := bit6_lt_two m i.1
    have hn2 := bit6_lt_two n i.1
    by_cases h1 : bit6 m i.1 = 1
    · have h2 : bit6 n i.1 = 1 := of_decide_eq_true (hi.symm.trans (decide_eq_true h1))
      omega
    · have h2 : bit6 n i.1 ≠ 1 := of_decide_eq_false (hi.symm.trans (decide_eq_false h1))
      omega
  have h0 := hbit ⟨0, by decide⟩
  have h1 := hbit ⟨1, by decide⟩
  have h2 := hbit ⟨2, by decide⟩
  have h3 := hbit ⟨3, by decide⟩
  have h4 := hbit ⟨4, by decide⟩
  have h5 := hbit ⟨5, by decide⟩
  have rm := mask_reconstruct_fin ⟨m, hm⟩
  have rn := mask_reconstruct_fin ⟨n, hn⟩
  dsimp at rm rn
  rw [← rm, ← rn, h0, h1, h2, h3, h4, h5]

private def permDigit (q : ℕ) : ℕ → ℕ
  | 0 => q % 6
  | 1 => (q / 6) % 6
  | 2 => (q / 36) % 6
  | 3 => (q / 216) % 6
  | 4 => (q / 1296) % 6
  | _ => (q / 7776) % 6

private theorem permDigit_lt (q i : ℕ) : permDigit q i < 6 := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp only [permDigit] <;> omega

private def permFin (q : ℕ) : Fin 6 → Fin 6 :=
  fun i => ⟨permDigit q i.1, permDigit_lt q i.1⟩

private def isPermCode (q : ℕ) : Bool :=
  let d0 := permDigit q 0
  let d1 := permDigit q 1
  let d2 := permDigit q 2
  let d3 := permDigit q 3
  let d4 := permDigit q 4
  let d5 := permDigit q 5
  d0 != d1 && d0 != d2 && d0 != d3 && d0 != d4 && d0 != d5 &&
  d1 != d2 && d1 != d3 && d1 != d4 && d1 != d5 &&
  d2 != d3 && d2 != d4 && d2 != d5 &&
  d3 != d4 && d3 != d5 && d4 != d5

private theorem permFin_injective (q : ℕ) (hq : isPermCode q = true) :
    Function.Injective (permFin q) := by
  simp only [isPermCode, Bool.and_eq_true, bne_iff_ne, and_assoc] at hq
  rcases hq with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hd : permDigit q i = permDigit q j := congrArg Fin.val hij
  interval_cases i <;> interval_cases j <;> first | rfl | exact False.elim (by omega)

private noncomputable def permEquiv (q : ℕ) (hq : isPermCode q = true) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (permFin q) (Finite.injective_iff_bijective.mp (permFin_injective q hq))

private def applyPermMask (q m : ℕ) : ℕ :=
  bit6 m (permDigit q 0) +
  2 * bit6 m (permDigit q 1) +
  4 * bit6 m (permDigit q 2) +
  8 * bit6 m (permDigit q 3) +
  16 * bit6 m (permDigit q 4) +
  32 * bit6 m (permDigit q 5)

private theorem applyPermMask_lt (q m : ℕ) : applyPermMask q m < 64 := by
  dsimp [applyPermMask]
  have h0 := bit6_lt_two m (permDigit q 0)
  have h1 := bit6_lt_two m (permDigit q 1)
  have h2 := bit6_lt_two m (permDigit q 2)
  have h3 := bit6_lt_two m (permDigit q 3)
  have h4 := bit6_lt_two m (permDigit q 4)
  have h5 := bit6_lt_two m (permDigit q 5)
  omega

private theorem maskBits_applyPermMask (q m : ℕ) (i : Fin 6) :
    maskBits (applyPermMask q m) i = maskBits m (permFin q i) := by
  let b0 := bit6 m (permDigit q 0)
  let b1 := bit6 m (permDigit q 1)
  let b2 := bit6 m (permDigit q 2)
  let b3 := bit6 m (permDigit q 3)
  let b4 := bit6 m (permDigit q 4)
  let b5 := bit6 m (permDigit q 5)
  have hb0 : b0 < 2 := bit6_lt_two m (permDigit q 0)
  have hb1 : b1 < 2 := bit6_lt_two m (permDigit q 1)
  have hb2 : b2 < 2 := bit6_lt_two m (permDigit q 2)
  have hb3 : b3 < 2 := bit6_lt_two m (permDigit q 3)
  have hb4 : b4 < 2 := bit6_lt_two m (permDigit q 4)
  have hb5 : b5 < 2 := bit6_lt_two m (permDigit q 5)
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 0 = b0 by
      change (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) % 2 = b0; omega)
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 1 = b1 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 2) % 2 = b1; omega)
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 2 = b2 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 4) % 2 = b2; omega)
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 3 = b3 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 8) % 2 = b3; omega)
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 4 = b4 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 16) % 2 = b4; omega)
  · exact decide_eq_one_congr (show bit6 (applyPermMask q m) 5 = b5 by
      change ((b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5) / 32) % 2 = b5; omega)

private theorem applyPermMask_injOn (q : ℕ) (hq : isPermCode q = true)
    {S : Finset ℕ} (hS : ∀ m ∈ S, m < 64) :
    Set.InjOn (applyPermMask q) S := by
  intro m hm n hn hmn
  apply eq_of_maskBits_eq (hS m hm) (hS n hn)
  funext j
  obtain ⟨i, rfl⟩ := (permEquiv q hq).surjective j
  have h1 : maskBits (applyPermMask q m) i = maskBits m (permEquiv q hq i) :=
    maskBits_applyPermMask q m i
  have h2 : maskBits (applyPermMask q n) i = maskBits n (permEquiv q hq i) :=
    maskBits_applyPermMask q n i
  rw [← h1, ← h2, hmn]

private def p0Fun : Fin 3 × Bool → Fin 6
  | (⟨0, _⟩, false) => ⟨0, by decide⟩
  | (⟨0, _⟩, true)  => ⟨1, by decide⟩
  | (⟨1, _⟩, false) => ⟨2, by decide⟩
  | (⟨1, _⟩, true)  => ⟨3, by decide⟩
  | (⟨2, _⟩, false) => ⟨4, by decide⟩
  | (⟨2, _⟩, true)  => ⟨5, by decide⟩

private def p0Inv : Fin 6 → Fin 3 × Bool
  | ⟨0, _⟩ => (⟨0, by decide⟩, false)
  | ⟨1, _⟩ => (⟨0, by decide⟩, true)
  | ⟨2, _⟩ => (⟨1, by decide⟩, false)
  | ⟨3, _⟩ => (⟨1, by decide⟩, true)
  | ⟨4, _⟩ => (⟨2, by decide⟩, false)
  | ⟨5, _⟩ => (⟨2, by decide⟩, true)

private def p0Equiv : (Fin 3 × Bool) ≃ Fin 6 where
  toFun := p0Fun
  invFun := p0Inv
  left_inv := by rintro ⟨⟨i, hi⟩, b⟩; interval_cases i <;> cases b <;> rfl
  right_inv := by rintro ⟨i, hi⟩; interval_cases i <;> rfl

private def rowP0 (m : ℕ) : Ranks.InitialRow (Fin 3) :=
  fun i => Orientations.entry (maskBits m (p0Equiv (i, false)), maskBits m (p0Equiv (i, true))) false

private def HasFeasiblePairing (S : Finset ℕ) : Prop :=
  ∃ p : (Fin 3 × Bool) ≃ Fin 6,
    Ranks.Feasible (fun m : S =>
      fun i : Fin 3 =>
        Orientations.entry (maskBits m.1 (p (i, false)), maskBits m.1 (p (i, true))) false)

private theorem hasFeasiblePairing_of_perm (q : ℕ) (hq : isPermCode q = true)
    (S : Finset ℕ) (h : HasFeasiblePairing (S.image (applyPermMask q))) :
    HasFeasiblePairing S := by
  obtain ⟨p', r', hr', hn'⟩ := h
  refine ⟨p'.trans (permEquiv q hq), ?_⟩
  let lift : S → S.image (applyPermMask q) :=
    fun m => ⟨applyPermMask q m.1, Finset.mem_image_of_mem (applyPermMask q) m.2⟩
  refine ⟨fun m => r' (lift m), fun m => ?_, fun a b => hn' (lift a) (lift b)⟩
  have hrow : (fun i : Fin 3 =>
      Orientations.entry (maskBits m.1 ((p'.trans (permEquiv q hq)) (i, false)),
                          maskBits m.1 ((p'.trans (permEquiv q hq)) (i, true))) false) =
      (fun i : Fin 3 =>
      Orientations.entry (maskBits (lift m).1 (p' (i, false)),
                          maskBits (lift m).1 (p' (i, true))) false) := by
    funext i
    simp only [lift, Equiv.trans_apply]
    have hf : maskBits (applyPermMask q m.1) (p' (i, false)) =
        maskBits m.1 (permEquiv q hq (p' (i, false))) :=
      maskBits_applyPermMask q m.1 (p' (i, false))
    have ht : maskBits (applyPermMask q m.1) (p' (i, true)) =
        maskBits m.1 (permEquiv q hq (p' (i, true))) :=
      maskBits_applyPermMask q m.1 (p' (i, true))
    rw [hf, ht]
  dsimp only
  rw [hrow]
  exact hr' (lift m)

/-! ## Rank-code arithmetic and completion checks -/

private def pairCode (m i : ℕ) : ℕ :=
  let b0 := bit6 m (2 * i)
  let b1 := bit6 m (2 * i + 1)
  if b0 == 0 && b1 == 0 then 3
  else if b0 == 1 && b1 == 1 then 1
  else if b0 == 1 then 0
  else 2

private def potBelowEntry (a b : ℕ) : Bool :=
  a == 3 || b == 3 || decide (a < b)

private def potBelow (m n : ℕ) : Bool :=
  potBelowEntry (pairCode m 0) (pairCode n 0) &&
  potBelowEntry (pairCode m 1) (pairCode n 1) &&
  potBelowEntry (pairCode m 2) (pairCode n 2)

private def compSingle (m : ℕ) (starHigh : Bool) : Option (ℕ × ℕ × ℕ) :=
  let r0 := pairCode m 0
  let r1 := pairCode m 1
  let r2 := pairCode m 2
  let sc := (if r0 == 3 then 1 else 0) + (if r1 == 3 then 1 else 0) + (if r2 == 3 then 1 else 0)
  if sc ≥ 2 then none
  else
    let sv := if starHigh then 4 else 0
    some (if r0 == 3 then sv else r0 + 1,
          if r1 == 3 then sv else r1 + 1,
          if r2 == 3 then sv else r2 + 1)

private def strictBelow3 (a b : ℕ × ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) && decide (a.2.1 < b.2.1) && decide (a.2.2 < b.2.2)

private def noConflictPair : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ) → Bool
  | none, _ => true
  | _, none => true
  | some a, some b => !(strictBelow3 a b) && !(strictBelow3 b a)

private theorem noConflictPair_refl (c : Option (ℕ × ℕ × ℕ)) :
    noConflictPair c c = true := by
  cases c with
  | none => rfl
  | some x =>
    simp only [noConflictPair, strictBelow3, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Or.inl (Or.inl (Nat.lt_irrefl _)), Or.inl (Or.inl (Nat.lt_irrefl _))⟩

private theorem noConflictPair_symm (a b : Option (ℕ × ℕ × ℕ)) :
    noConflictPair a b = noConflictPair b a := by
  cases a <;> cases b <;> simp [noConflictPair, Bool.and_comm]

private theorem pairCode_eq_fin :
    ∀ (m : Fin 64) (i : Fin 3),
      (rowP0 m.1 i = none ↔ pairCode m.1 i.1 = 3) ∧
      (∀ u : Fin 3, rowP0 m.1 i = some u ↔ pairCode m.1 i.1 = u.1) := by decide

private theorem compSingle_eq_complete_fin :
    ∀ (m : Fin 64) (tb : Bool),
      ¬ Ranks.MultiStar (rowP0 m.1) →
      compSingle m.1 tb = some
        ((Ranks.complete (rowP0 m.1) tb ⟨0, by decide⟩).1,
         (Ranks.complete (rowP0 m.1) tb ⟨1, by decide⟩).1,
         (Ranks.complete (rowP0 m.1) tb ⟨2, by decide⟩).1) := by
  unfold Ranks.MultiStar
  decide

private theorem potentialBelow_of_potBelow {m n : ℕ} (hm : m < 64) (hn : n < 64)
    (h : Ranks.PotentialBelow (rowP0 m) (rowP0 n)) : potBelow m n = true := by
  have hcoord : ∀ i : Fin 3, potBelowEntry (pairCode m i.1) (pairCode n i.1) = true := by
    intro i
    have hmi := pairCode_eq_fin ⟨m, hm⟩ i
    have hni := pairCode_eq_fin ⟨n, hn⟩ i
    cases h1 : rowP0 m i with
    | none =>
      have hp : pairCode m i.1 = 3 := hmi.1.mp h1
      simp [potBelowEntry, hp]
    | some u =>
      cases h2 : rowP0 n i with
      | none =>
        have hq : pairCode n i.1 = 3 := hni.1.mp h2
        simp [potBelowEntry, hq]
      | some v =>
        have hp : pairCode m i.1 = u.1 := (hmi.2 u).mp h1
        have hq : pairCode n i.1 = v.1 := (hni.2 v).mp h2
        have hlt : u.1 < v.1 := h i u v h1 h2
        simp [potBelowEntry, hp, hq, hlt]
  simp only [potBelow, Bool.and_eq_true]
  exact ⟨⟨hcoord ⟨0, by decide⟩, hcoord ⟨1, by decide⟩⟩, hcoord ⟨2, by decide⟩⟩

private theorem feasible_p0_of_noConflict (S : Finset ℕ) (hS64 : ∀ m ∈ S, m < 64)
    (t : ℕ → Bool)
    (hnc : ∀ a ∈ S, ∀ b ∈ S, noConflictPair (compSingle a (t a)) (compSingle b (t b)) = true) :
    Ranks.Feasible (fun m : S => rowP0 m.1) := by
  classical
  let r : S → Ranks.CompletedRow (Fin 3) := fun m =>
    if h : Ranks.MultiStar (rowP0 m.1) then
      Classical.choose (Ranks.multiStar_completion (rowP0 m.1) h)
    else
      Ranks.complete (rowP0 m.1) (t m.1)
  refine ⟨r, ?_, ?_⟩
  · intro m
    by_cases hm : Ranks.MultiStar (rowP0 m.1)
    · simpa only [r, dif_pos hm] using
        (Classical.choose_spec (Ranks.multiStar_completion (rowP0 m.1) hm)).1
    · simpa only [r, dif_neg hm] using Ranks.complete_completes (rowP0 m.1) (t m.1)
  · intro a b hlt
    by_cases ha : Ranks.MultiStar (rowP0 a.1)
    · exact ((Classical.choose_spec (Ranks.multiStar_completion (rowP0 a.1) ha)).2 (r b)).1
        (by simpa only [r, dif_pos ha] using hlt)
    by_cases hb : Ranks.MultiStar (rowP0 b.1)
    · exact ((Classical.choose_spec (Ranks.multiStar_completion (rowP0 b.1) hb)).2 (r a)).2
        (by simpa only [r, dif_pos hb] using hlt)
    have hcomp : Ranks.StrictBelow (Ranks.complete (rowP0 a.1) (t a.1))
        (Ranks.complete (rowP0 b.1) (t b.1)) := by
      simpa only [r, dif_neg ha, dif_neg hb] using hlt
    have hca := compSingle_eq_complete_fin ⟨a.1, hS64 a.1 a.2⟩ (t a.1) ha
    have hcb := compSingle_eq_complete_fin ⟨b.1, hS64 b.1 b.2⟩ (t b.1) hb
    have hpair := hnc a.1 a.2 b.1 b.2
    rw [hca, hcb] at hpair
    have h0 : (Ranks.complete (rowP0 a.1) (t a.1) ⟨0, by decide⟩).1 <
        (Ranks.complete (rowP0 b.1) (t b.1) ⟨0, by decide⟩).1 := hcomp ⟨0, by decide⟩
    have h1 : (Ranks.complete (rowP0 a.1) (t a.1) ⟨1, by decide⟩).1 <
        (Ranks.complete (rowP0 b.1) (t b.1) ⟨1, by decide⟩).1 := hcomp ⟨1, by decide⟩
    have h2 : (Ranks.complete (rowP0 a.1) (t a.1) ⟨2, by decide⟩).1 <
        (Ranks.complete (rowP0 b.1) (t b.1) ⟨2, by decide⟩).1 := hcomp ⟨2, by decide⟩
    simp only [noConflictPair, strictBelow3, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpair
    rcases hpair.1 with (h0' | h1') | h2'
    · exact h0' h0
    · exact h1' h1
    · exact h2' h2

/-! ## Pure structural list, sorting, and packing helpers -/

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => x == y || memNat x ys

private theorem memNat_iff (x : ℕ) (l : List ℕ) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

private theorem mem_insertSorted (x z : ℕ) (l : List ℕ) :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs with hlt heq
    · simp [List.mem_cons]
    · have hxy : x = y := beq_iff_eq.mp heq
      subst hxy
      simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

private theorem length_insertSorted_le (x : ℕ) (l : List ℕ) :
    (insertSorted x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    dsimp [insertSorted]
    split_ifs <;> simp <;> omega

private theorem pairwise_lt_insertSorted (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    dsimp [insertSorted]
    split_ifs with hlt heq
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hlt
      · exact Nat.lt_trans hlt (hl.1 z hz)
    · exact List.pairwise_cons.mpr hl
    · have hyx : y < x := by
        have hne : x ≠ y := fun h => heq (beq_iff_eq.mpr h)
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      rw [mem_insertSorted] at hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hl.1 z hz

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private theorem mem_sortList (z : ℕ) (l : List ℕ) : z ∈ sortList l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih =>
    simp only [sortList, mem_insertSorted, ih, List.mem_cons]

private theorem length_sortList_le (l : List ℕ) : (sortList l).length ≤ l.length := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih =>
    dsimp [sortList]
    exact (length_insertSorted_le x (sortList xs)).trans (Nat.succ_le_succ ih)

private theorem pairwise_lt_sortList (l : List ℕ) : (sortList l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => exact pairwise_lt_insertSorted x ih

private theorem nodup_of_pairwise_lt {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp (fun hlt => Nat.ne_of_lt hlt)

private theorem nodup_sortList (l : List ℕ) : (sortList l).Nodup :=
  nodup_of_pairwise_lt (pairwise_lt_sortList l)

private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, b => insertSorted a (mergeSorted as b)

private theorem mem_mergeSorted (z : ℕ) (a b : List ℕ) :
    z ∈ mergeSorted a b ↔ z ∈ a ∨ z ∈ b := by
  induction a with
  | nil => simp [mergeSorted]
  | cons x xs ih =>
    simp only [mergeSorted, mem_insertSorted, ih, List.mem_cons]
    tauto

private theorem pairwise_lt_mergeSorted (a : List ℕ) {b : List ℕ} (hb : b.Pairwise (· < ·)) :
    (mergeSorted a b).Pairwise (· < ·) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => exact pairwise_lt_insertSorted x ih

private def subList : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, b => memNat x b && subList xs b

private theorem subList_iff (a b : List ℕ) :
    subList a b = true ↔ ∀ x ∈ a, x ∈ b := by
  induction a with
  | nil => simp [subList]
  | cons x xs ih =>
    simp only [subList, Bool.and_eq_true, memNat_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro h
      exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

private def isStrictSortedAux (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (prev < x) && decide (x < 64) && isStrictSortedAux x xs

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x < 64) && isStrictSortedAux x xs

private theorem isStrictSortedAux_sound (prev : ℕ) (l : List ℕ)
    (h : isStrictSortedAux prev l = true) :
    (∀ x ∈ l, prev < x ∧ x < 64) ∧ l.Pairwise (· < ·) := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [isStrictSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpx, hx64⟩, hxs⟩ := h
    obtain ⟨hall, hpw⟩ := ih x hxs
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun y hy => (hall y hy).1, hpw⟩⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hpx, hx64⟩
    · exact ⟨Nat.lt_trans hpx (hall y hy).1, (hall y hy).2⟩

private theorem isStrictSorted_sound (l : List ℕ) (h : isStrictSorted l = true) :
    (∀ x ∈ l, x < 64) ∧ l.Pairwise (· < ·) := by
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hall, hpw⟩ := isStrictSortedAux_sound x xs h.2
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun y hy => (hall y hy).1, hpw⟩⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1
    · exact (hall y hy).2

private def packList : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 65 * packList xs

private def unpackFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n == 0 then [] else (n % 65 - 1) :: unpackFuel fuel (n / 65)

private def unpackList (n : ℕ) : List ℕ := unpackFuel 6 n

private theorem unpackFuel_packList (fuel : ℕ) (l : List ℕ)
    (hlen : l.length ≤ fuel) (hlt : ∀ x ∈ l, x < 64) :
    unpackFuel fuel (packList l) = l := by
  induction l generalizing fuel with
  | nil =>
    cases fuel <;> simp [packList, unpackFuel]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hx : x < 64 := hlt x (by simp)
      have hne : ¬ ((x + 1 + 65 * packList xs == 0) = true) := by
        rw [beq_iff_eq]; omega
      have hmod : (x + 1 + 65 * packList xs) % 65 - 1 = x := by omega
      have hdiv : (x + 1 + 65 * packList xs) / 65 = packList xs := by omega
      change unpackFuel (fuel + 1) (x + 1 + 65 * packList xs) = x :: xs
      rw [unpackFuel, if_neg hne, hmod, hdiv]
      congr 1
      exact ih fuel (by simp at hlen; omega) (fun y hy => hlt y (by simp [hy]))

private def eraseAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: eraseAt xs n

private theorem mem_eraseAt (l : List ℕ) (n x : ℕ) (hx : x ∈ eraseAt l n) : x ∈ l := by
  induction l generalizing n with
  | nil => simp [eraseAt] at hx
  | cons a as ih =>
    cases n with
    | zero => exact List.mem_cons_of_mem a hx
    | succ n =>
      simp only [eraseAt, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih n hx)

private theorem length_eraseAt_le (l : List ℕ) (n : ℕ) : (eraseAt l n).length ≤ l.length := by
  induction l generalizing n with
  | nil => simp [eraseAt]
  | cons a as ih =>
    cases n with
    | zero => simp [eraseAt]
    | succ n =>
      simp only [eraseAt, List.length_cons]
      exact Nat.succ_le_succ (ih n)

private theorem toFinset_card_eq_length {l : List ℕ} (hl : l.Nodup) :
    l.toFinset.card = l.length := by
  rw [← List.toFinset_eq hl]
  rfl

private def mapComps : List ℕ → ℕ → List (Option (ℕ × ℕ × ℕ))
  | [], _ => []
  | m :: rest, tb => compSingle m (tb % 2 == 1) :: mapComps rest (tb / 2)

private def checkListComp (ms : List ℕ) (tb : ℕ) : Bool :=
  let cs := mapComps ms tb
  cs.all (fun ca => cs.all (fun cb => noConflictPair ca cb))

private def tOfList : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | x :: rest, tb, m => if m == x then (tb % 2 == 1) else tOfList rest (tb / 2) m

private theorem compSingle_tOfList_mem (ms : List ℕ) (hnd : ms.Nodup) (tb m : ℕ) (hm : m ∈ ms) :
    compSingle m (tOfList ms tb m) ∈ mapComps ms tb := by
  induction ms generalizing tb with
  | nil => cases hm
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp [tOfList, mapComps]
    · have hne : m ≠ x := fun h => hnd.1 (h ▸ hm)
      dsimp [tOfList, mapComps]
      rw [if_neg (by simp only [beq_iff_eq]; exact hne)]
      exact List.mem_cons_of_mem _ (ih hnd.2 (tb / 2) hm)

private theorem feasible_p0_of_checkListComp (S : Finset ℕ) (hS64 : ∀ m ∈ S, m < 64)
    (ms : List ℕ) (hnd : ms.Nodup) (hSub : ∀ m ∈ S, m ∈ ms) (tb : ℕ)
    (hchk : checkListComp ms tb = true) :
    HasFeasiblePairing S := by
  refine ⟨p0Equiv, feasible_p0_of_noConflict S hS64 (tOfList ms tb) ?_⟩
  intro a ha b hb
  have hca := compSingle_tOfList_mem ms hnd tb a (hSub a ha)
  have hcb := compSingle_tOfList_mem ms hnd tb b (hSub b hb)
  dsimp [checkListComp] at hchk
  have h1 := (List.all_eq_true.mp hchk) _ hca
  exact (List.all_eq_true.mp h1) _ hcb

private theorem feasible_p0_of_extend_t5 (S : Finset ℕ) (hS64 : ∀ m ∈ S, m < 64)
    (tms : List ℕ) (hnd : tms.Nodup) (t5 x : ℕ) (hxNot : x ∉ tms)
    (hEq : S = insert x tms.toFinset) (hchk5 : checkListComp tms t5 = true)
    (sb : Bool)
    (hext : (mapComps tms t5).all (fun c5 => noConflictPair c5 (compSingle x sb)) = true) :
    HasFeasiblePairing S := by
  let t : ℕ → Bool := fun m => if m = x then sb else tOfList tms t5 m
  refine ⟨p0Equiv, feasible_p0_of_noConflict S hS64 t ?_⟩
  intro a ha b hb
  rw [hEq, Finset.mem_insert, List.mem_toFinset] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact noConflictPair_refl _
    · have hba : b ≠ a := fun h => hxNot (h ▸ hb)
      have hcb := compSingle_tOfList_mem tms hnd t5 b hb
      have hpair := (List.all_eq_true.mp hext) _ hcb
      dsimp [t]
      rw [if_pos rfl, if_neg hba, noConflictPair_symm]
      exact hpair
  · have hax : a ≠ x := fun h => hxNot (h ▸ ha)
    have hca := compSingle_tOfList_mem tms hnd t5 a ha
    rcases hb with rfl | hb
    · have hpair := (List.all_eq_true.mp hext) _ hca
      dsimp [t]
      rw [if_neg hax, if_pos rfl]
      exact hpair
    · have hbx : b ≠ x := fun h => hxNot (h ▸ hb)
      have hcb := compSingle_tOfList_mem tms hnd t5 b hb
      dsimp [t]
      rw [if_neg hax, if_neg hbx]
      dsimp [checkListComp] at hchk5
      exact (List.all_eq_true.mp ((List.all_eq_true.mp hchk5) _ hca)) _ hcb

/-! ## Stage 1: Every `p₀`-infeasible set of ≤ 6 rows contains one of the 759 cores -/

private def fixedList : List ℕ :=
  [21, 22, 23, 25, 26, 27, 29, 30, 31, 37, 38, 39, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 61, 62, 63]

private def osList : List ℕ :=
  [5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 28, 33, 34, 35, 36, 40, 44, 49, 50, 51, 52, 56, 60]

private theorem fixed_iff_mem_fixedList_fin :
    ∀ m : Fin 64, Ranks.Fixed (rowP0 m.1) ↔ m.1 ∈ fixedList := by
  unfold Ranks.Fixed
  decide

private theorem oneStar_iff_mem_osList_fin :
    ∀ m : Fin 64, Ranks.OneStar (rowP0 m.1) ↔ m.1 ∈ osList := by
  unfold Ranks.OneStar
  decide

private theorem fixed_lt_64 : ∀ m ∈ fixedList, m < 64 := by decide

private theorem os_lt_64 : ∀ m ∈ osList, m < 64 := by decide

private theorem fixed_disjoint_os : ∀ m ∈ fixedList, m ∉ osList := by decide

private def coveredByCores (c : List ℕ) : Bool :=
  (coresBigTree.contains (packList c) ||
    (c.length == 6 && (List.range 6).any (fun i => coresBigTree.contains (packList (eraseAt c i))))) ||
  coresSmallPacked.any (fun cp => subList (unpackList cp) c)

private def IsCorePacked (cp : ℕ) : Prop :=
  cp ∈ coresSmallPacked ∨ coresBigTree.contains cp = true

private theorem coveredByCores_sound (c : List ℕ) (hlen : c.length ≤ 6)
    (hlt : ∀ x ∈ c, x < 64) (hc : coveredByCores c = true) :
    ∃ cp, IsCorePacked cp ∧ ∀ x ∈ unpackList cp, x ∈ c := by
  simp only [coveredByCores, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true] at hc
  rcases hc with (hbig | ⟨_, i, _, hi⟩) | ⟨cp, hcp, hsub⟩
  · refine ⟨packList c, Or.inr hbig, ?_⟩
    rw [unpackList, unpackFuel_packList 6 c hlen hlt]
    intro x hx; exact hx
  · refine ⟨packList (eraseAt c i), Or.inr hi, ?_⟩
    rw [unpackList, unpackFuel_packList 6 (eraseAt c i)
      ((length_eraseAt_le c i).trans hlen) (fun x hx => hlt x (mem_eraseAt c i x hx))]
    intro x hx
    exact mem_eraseAt c i x hx
  · exact ⟨cp, Or.inl hcp, (subList_iff _ _).mp hsub⟩

private def checkCoresSortedBST : NatBST → Bool
  | .e => true
  | .l v => isStrictSorted (unpackList v)
  | .n v l r =>
    isStrictSorted (unpackList v) && checkCoresSortedBST l && checkCoresSortedBST r

set_option maxHeartbeats 1000000 in
private theorem cores_sorted_small :
    coresSmallPacked.all (fun cp => isStrictSorted (unpackList cp)) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem cores_sorted_big : checkCoresSortedBST coresBigTree = true := by decide +kernel

private theorem checkCoresSortedBST_sound (t : NatBST) (ht : checkCoresSortedBST t = true)
    (cp : ℕ) (hmem : t.contains cp = true) :
    isStrictSorted (unpackList cp) = true := by
  induction t with
  | e => simp [NatBST.contains] at hmem
  | l v =>
    simp only [NatBST.contains, beq_iff_eq] at hmem
    subst hmem
    exact ht
  | n v l r ihl ihr =>
    simp only [checkCoresSortedBST, Bool.and_eq_true] at ht
    simp only [NatBST.contains] at hmem
    split_ifs at hmem with heq hlt
    · have hcv : cp = v := beq_iff_eq.mp heq
      subst hcv
      exact ht.1.1
    · exact ihl ht.1.2 hmem
    · exact ihr ht.2 hmem

private theorem core_pairwise_lt {cp : ℕ} (hcp : IsCorePacked cp) :
    (unpackList cp).Pairwise (· < ·) := by
  rcases hcp with hsmall | hbig
  · exact (isStrictSorted_sound _ ((List.all_eq_true.mp cores_sorted_small) cp hsmall)).2
  · exact (isStrictSorted_sound _ (checkCoresSortedBST_sound coresBigTree cores_sorted_big cp hbig)).2

private def checkFixedPairs : Bool :=
  fixedList.all (fun l => fixedList.all (fun u =>
    !(potBelow l u) || coveredByCores (sortList [l, u])))

set_option maxHeartbeats 1000000 in
private theorem checkFixedPairs_ok : checkFixedPairs = true := by decide +kernel

private def checkChainFuel (u : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, cur, vis =>
    fixedList.all (fun l => !(potBelow l cur) || coveredByCores (insertSorted l vis)) &&
    osList.all (fun nxt => !(potBelow u nxt && potBelow nxt cur && !(memNat nxt vis)))
  | fuel + 1, cur, vis =>
    fixedList.all (fun l => !(potBelow l cur) || coveredByCores (insertSorted l vis)) &&
    osList.all (fun nxt =>
      if !(memNat nxt vis) && potBelow nxt cur then
        checkChainFuel u fuel nxt (insertSorted nxt vis)
      else true)

private def checkChainsFromU (u : ℕ) : Bool :=
  osList.all (fun b =>
    if potBelow b u then checkChainFuel u 3 b (insertSorted b [u]) else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c1 :
    checkChainsFromU 21 = true ∧ checkChainsFromU 22 = true ∧ checkChainsFromU 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c2 :
    checkChainsFromU 25 = true ∧ checkChainsFromU 26 = true ∧ checkChainsFromU 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c3 :
    checkChainsFromU 29 = true ∧ checkChainsFromU 30 = true ∧ checkChainsFromU 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c4 :
    checkChainsFromU 37 = true ∧ checkChainsFromU 38 = true ∧ checkChainsFromU 39 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c5 :
    checkChainsFromU 41 = true ∧ checkChainsFromU 42 = true ∧ checkChainsFromU 43 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c6 :
    checkChainsFromU 45 = true ∧ checkChainsFromU 46 = true ∧ checkChainsFromU 47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c7 :
    checkChainsFromU 53 = true ∧ checkChainsFromU 54 = true ∧ checkChainsFromU 55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c8 :
    checkChainsFromU 57 = true ∧ checkChainsFromU 58 = true ∧ checkChainsFromU 59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checkChains_c9 :
    checkChainsFromU 61 = true ∧ checkChainsFromU 62 = true ∧ checkChainsFromU 63 = true := by
  decide +kernel

private theorem checkChains_of_mem {u : ℕ} (hu : u ∈ fixedList) : checkChainsFromU u = true := by
  simp only [fixedList, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkChains_c1.1
  · exact checkChains_c1.2.1
  · exact checkChains_c1.2.2
  · exact checkChains_c2.1
  · exact checkChains_c2.2.1
  · exact checkChains_c2.2.2
  · exact checkChains_c3.1
  · exact checkChains_c3.2.1
  · exact checkChains_c3.2.2
  · exact checkChains_c4.1
  · exact checkChains_c4.2.1
  · exact checkChains_c4.2.2
  · exact checkChains_c5.1
  · exact checkChains_c5.2.1
  · exact checkChains_c5.2.2
  · exact checkChains_c6.1
  · exact checkChains_c6.2.1
  · exact checkChains_c6.2.2
  · exact checkChains_c7.1
  · exact checkChains_c7.2.1
  · exact checkChains_c7.2.2
  · exact checkChains_c8.1
  · exact checkChains_c8.2.1
  · exact checkChains_c8.2.2
  · exact checkChains_c9.1
  · exact checkChains_c9.2.1
  · exact checkChains_c9.2.2

private theorem checkChainFuel_sound (u : ℕ) :
    ∀ (fuel : ℕ) (cur : ℕ) (vis : List ℕ) (rest : List ℕ) (l : ℕ),
      checkChainFuel u fuel cur vis = true →
      rest.length ≤ fuel + 1 →
      (rest.length = fuel + 1 → l = u) →
      (∀ x ∈ vis, x < 64) →
      vis.length + fuel ≤ 5 →
      l ∈ fixedList →
      (∀ x ∈ rest, x ∈ osList) →
      (∀ x ∈ rest, x ∉ vis) →
      rest.Nodup →
      (cur :: rest).IsChain (fun a b => potBelow b a = true) →
      potBelow l ((cur :: rest).getLast (by simp)) = true →
      ∃ cp, IsCorePacked cp ∧ ∀ x ∈ unpackList cp, x = l ∨ x ∈ rest ∨ x ∈ vis := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur vis rest l hchk hlen hequl hvis64 HvisLen hlF hrestOs hrestNvis hrestNd hchain hlast
    simp only [checkChainFuel, Bool.and_eq_true] at hchk
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have hcov : coveredByCores (insertSorted l vis) = true := by
        have h1 := (List.all_eq_true.mp hchk.1) l hlF
        simp only [Bool.or_eq_true, Bool.not_eq_true', hlast, Bool.true_eq_false, false_or] at h1
        exact h1
      have hlen' : (insertSorted l vis).length ≤ 6 :=
        (length_insertSorted_le l vis).trans (by omega)
      have hlt' : ∀ x ∈ insertSorted l vis, x < 64 := by
        intro x hx
        rw [mem_insertSorted] at hx
        rcases hx with rfl | hx
        · exact fixed_lt_64 _ hlF
        · exact hvis64 x hx
      obtain ⟨cp, hcp, hsub⟩ := coveredByCores_sound _ hlen' hlt' hcov
      refine ⟨cp, hcp, fun x hx => ?_⟩
      have hx' := (mem_insertSorted l x vis).mp (hsub x hx)
      rcases hx' with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx')
    | cons nxt tail =>
      cases tail with
      | nil =>
        have hlu : l = u := hequl rfl
        subst hlu
        have hlast' : potBelow l nxt = true := by
          simpa using hlast
        have hstep : potBelow nxt cur = true := (List.isChain_cons_cons.mp hchain).1
        have hnxtOs : nxt ∈ osList := hrestOs nxt (by simp)
        have hnxtNvis : memNat nxt vis = false := by
          cases h : memNat nxt vis with
          | false => rfl
          | true => exact False.elim (hrestNvis nxt (by simp) ((memNat_iff nxt vis).mp h))
        have hbad := (List.all_eq_true.mp hchk.2) nxt hnxtOs
        simp [hlast', hstep, hnxtNvis] at hbad
      | cons _ _ =>
        simp at hlen
  | succ fuel ih =>
    intro cur vis rest l hchk hlen hequl hvis64 HvisLen hlF hrestOs hrestNvis hrestNd hchain hlast
    simp only [checkChainFuel, Bool.and_eq_true] at hchk
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have hcov : coveredByCores (insertSorted l vis) = true := by
        have h1 := (List.all_eq_true.mp hchk.1) l hlF
        simp only [Bool.or_eq_true, Bool.not_eq_true', hlast, Bool.true_eq_false, false_or] at h1
        exact h1
      have hlen' : (insertSorted l vis).length ≤ 6 :=
        (length_insertSorted_le l vis).trans (by omega)
      have hlt' : ∀ x ∈ insertSorted l vis, x < 64 := by
        intro x hx
        rw [mem_insertSorted] at hx
        rcases hx with rfl | hx
        · exact fixed_lt_64 _ hlF
        · exact hvis64 x hx
      obtain ⟨cp, hcp, hsub⟩ := coveredByCores_sound _ hlen' hlt' hcov
      refine ⟨cp, hcp, fun x hx => ?_⟩
      have hx' := (mem_insertSorted l x vis).mp (hsub x hx)
      rcases hx' with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx')
    | cons nxt rest' =>
      rw [List.nodup_cons] at hrestNd
      have hstep : potBelow nxt cur = true := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (nxt :: rest').IsChain (fun a b => potBelow b a = true) :=
        (List.isChain_cons_cons.mp hchain).2
      have hnxtOs : nxt ∈ osList := hrestOs nxt (by simp)
      have hnxtNvis : memNat nxt vis = false := by
        cases h : memNat nxt vis with
        | false => rfl
        | true => exact False.elim (hrestNvis nxt (by simp) ((memNat_iff nxt vis).mp h))
      have hrec : checkChainFuel u fuel nxt (insertSorted nxt vis) = true := by
        have h1 := (List.all_eq_true.mp hchk.2) nxt hnxtOs
        simpa [hnxtNvis, hstep] using h1
      have hlast' : potBelow l ((nxt :: rest').getLast (by simp)) = true := by
        simpa [List.getLast_cons (by simp : nxt :: rest' ≠ [])] using hlast
      have hvis'64 : ∀ x ∈ insertSorted nxt vis, x < 64 := by
        intro x hx
        rw [mem_insertSorted] at hx
        rcases hx with rfl | hx
        · exact os_lt_64 _ hnxtOs
        · exact hvis64 x hx
      have hvis'Len : (insertSorted nxt vis).length + fuel ≤ 5 := by
        have := length_insertSorted_le nxt vis
        omega
      have hrest'Nvis : ∀ x ∈ rest', x ∉ insertSorted nxt vis := by
        intro x hx hmem
        rw [mem_insertSorted] at hmem
        rcases hmem with rfl | hmem
        · exact hrestNd.1 hx
        · exact hrestNvis x (by simp [hx]) hmem
      obtain ⟨cp, hcp, hsub⟩ := ih nxt (insertSorted nxt vis) rest' l hrec
        (by simp at hlen; omega)
        (fun h => hequl (by simp [h]))
        hvis'64 hvis'Len hlF
        (fun x hx => hrestOs x (by simp [hx]))
        hrest'Nvis hrestNd.2 hchain' hlast'
      refine ⟨cp, hcp, fun x hx => ?_⟩
      rcases hsub x hx with rfl | hx' | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [hx']))
      · rw [mem_insertSorted] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr hx')

private theorem list_split_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨l₁, l₂, rfl⟩ := ih h
      exact ⟨x :: l₁, l₂, rfl⟩

private theorem nodup_of_append_left {α : Type*} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h ⊢
    exact ⟨fun hx => h.1 (List.mem_append_left l₂ hx), ih h.2⟩

private theorem nodup_append_singleton {α : Type*} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at ha
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨hl.1, Ne.symm ha.1⟩, ih hl.2 ha.2⟩

private theorem nodup_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2⟩
    rintro ⟨y, hy, hyx⟩
    exact hl.1 (hf hyx ▸ hy)

private theorem forced_exists_nodup_chain {V : Type*} (rows : V → Ranks.InitialRow (Fin 3))
    {x : V} (hf : Ranks.Forced (Ranks.DirectOne rows) (Ranks.Implies rows) x) :
    ∃ L : List V, L.Nodup ∧ (∀ c ∈ L, Ranks.OneStar (rows c)) ∧
      L.IsChain (fun a b => Ranks.PotentialBelow (rows b) (rows a)) ∧
      ∃ hne : L ≠ [], Ranks.DirectOne rows (L.head hne) ∧ L.getLast hne = x := by
  classical
  induction hf with
  | @seed x hx =>
    refine ⟨[x], by simp, fun c hc => by simp at hc; exact hc ▸ hx.1, List.IsChain.singleton x,
      by simp, hx, by simp⟩
  | @step x y _ himp ih =>
    obtain ⟨L, hnd, hos, hch, hne, hhead, hlast⟩ := ih
    by_cases hy : y ∈ L
    · obtain ⟨L₁, L₂, hEq⟩ := list_split_mem hy
      have hEq' : L = (L₁ ++ [y]) ++ L₂ := by simpa [List.append_assoc] using hEq
      refine ⟨L₁ ++ [y], nodup_of_append_left (hEq' ▸ hnd),
        fun c hc => hos c (hEq' ▸ List.mem_append_left L₂ hc),
        (hEq' ▸ hch).left_of_append, by simp, ?_, List.getLast_append_singleton L₁⟩
      cases L₁ with
      | nil =>
        have hLy : L = y :: L₂ := by simpa using hEq
        have hhy : L.head hne = y := by subst hLy; rfl
        simpa [hhy] using hhead
      | cons a as =>
        have hLa : L = a :: (as ++ y :: L₂) := by simpa using hEq
        have hha : L.head hne = a := by subst hLa; rfl
        simpa [hha] using hhead
    · refine ⟨L ++ [y], nodup_append_singleton hnd hy, ?_, ?_, by simp, ?_,
        List.getLast_append_singleton L⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact hos c hc
        · exact himp.2.1
      · refine List.IsChain.append hch (List.IsChain.singleton y) ?_
        intro a ha b hb
        have hax : a = x := by
          rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
          exact ha.symm.trans hlast
        have hby : b = y := by
          simp at hb
          exact hb.symm
        subst hax; subst hby
        exact himp.2.2
      · cases L with
        | nil => exact False.elim (hne rfl)
        | cons a as => simpa using hhead

private theorem exists_core_of_not_feasible_p0 (S : Finset ℕ)
    (hS64 : ∀ m ∈ S, m < 64) (hScard : S.card ≤ 6)
    (hNF : ¬ Ranks.Feasible (fun m : S => rowP0 m.1)) :
    ∃ cp, IsCorePacked cp ∧ ∀ x ∈ unpackList cp, x ∈ S := by
  let rows : S → Ranks.InitialRow (Fin 3) := fun m => rowP0 m.1
  rw [Ranks.feasible_iff_constraints, Ranks.choice_exists_iff] at hNF
  by_cases hfp : Ranks.NoFixedPair rows
  · have hex : ∃ x : S, Ranks.Forced (Ranks.DirectOne rows) (Ranks.Implies rows) x ∧
        Ranks.DirectZero rows x := by
      by_contra hn
      exact hNF ⟨hfp, hn⟩
    obtain ⟨x, hf, hz⟩ := hex
    obtain ⟨L, hndL, hosL, hchL, hneL, hdir1, hlastL⟩ := forced_exists_nodup_chain rows hf
    obtain ⟨_, u, huFix, hheadU⟩ := hdir1
    obtain ⟨_, l, hlFix, hlLast⟩ := hz
    have huF : u.1 ∈ fixedList := (fixed_iff_mem_fixedList_fin ⟨u.1, hS64 u.1 u.2⟩).mp huFix
    have hlF : l.1 ∈ fixedList := (fixed_iff_mem_fixedList_fin ⟨l.1, hS64 l.1 l.2⟩).mp hlFix
    let cs : List ℕ := L.map Subtype.val
    have hndCs : cs.Nodup := nodup_map_injective Subtype.val_injective hndL
    have hcsS : ∀ c ∈ cs, c ∈ S := by
      intro c hc
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hc
      exact m.2
    have hcsOs : ∀ c ∈ cs, c ∈ osList := by
      intro c hc
      obtain ⟨m, hmL, rfl⟩ := List.mem_map.mp hc
      exact (oneStar_iff_mem_osList_fin ⟨m.1, hS64 m.1 m.2⟩).mp (hosL m hmL)
    have hchCs : cs.IsChain (fun a b => potBelow b a = true) :=
      List.isChain_map_of_isChain Subtype.val
        (fun a b hp => potentialBelow_of_potBelow (hS64 b.1 b.2) (hS64 a.1 a.2) hp) hchL
    have huNcs : u.1 ∉ cs := fun hmem => fixed_disjoint_os u.1 huF (hcsOs u.1 hmem)
    have hndUcs : (u.1 :: cs).Nodup := List.nodup_cons.mpr ⟨huNcs, hndCs⟩
    have hsubUcs : (u.1 :: cs).toFinset ⊆ S := by
      intro z hz
      rw [List.mem_toFinset, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact u.2
      · exact hcsS z hz
    have hcardUcs : (u.1 :: cs).length ≤ 6 := by
      have hle := Finset.card_le_card hsubUcs
      rw [toFinset_card_eq_length hndUcs] at hle
      exact hle.trans hScard
    have hequl : cs.length = 5 → l.1 = u.1 := by
      intro hlen5
      have hcard6 : (u.1 :: cs).toFinset.card = 6 := by
        rw [toFinset_card_eq_length hndUcs, List.length_cons, hlen5]
      have hEqS : (u.1 :: cs).toFinset = S :=
        Finset.eq_of_subset_of_card_le hsubUcs (by omega)
      have hlIn : l.1 ∈ u.1 :: cs := by
        rw [← List.mem_toFinset, hEqS]
        exact l.2
      simp only [List.mem_cons] at hlIn
      rcases hlIn with hlu | hlCs
      · exact hlu
      · exact False.elim (fixed_disjoint_os l.1 hlF (hcsOs l.1 hlCs))
    cases hL : L with
    | nil => exact False.elim (hneL hL)
    | cons m0 restL =>
      have hcsEq : cs = m0.1 :: restL.map Subtype.val := by simp [cs, hL]
      let rest := restL.map Subtype.val
      have hm0Head : L.head hneL = m0 := by subst hL; rfl
      have hpot0 : potBelow m0.1 u.1 = true := by
        rw [hm0Head] at hheadU
        exact potentialBelow_of_potBelow (hS64 m0.1 m0.2) (hS64 u.1 u.2) hheadU
      have hm0Os : m0.1 ∈ osList := hcsOs m0.1 (by simp [hcsEq])
      have hchkU : checkChainsFromU u.1 = true := checkChains_of_mem huF
      have hfuel : checkChainFuel u.1 3 m0.1 (insertSorted m0.1 [u.1]) = true := by
        have h1 := (List.all_eq_true.mp hchkU) m0.1 hm0Os
        simpa [hpot0] using h1
      have hndCons : (m0.1 :: rest).Nodup := by simpa [hcsEq, rest] using hndCs
      rw [List.nodup_cons] at hndCons
      have hrestNvis : ∀ z ∈ rest, z ∉ insertSorted m0.1 [u.1] := by
        intro z hz hmem
        rw [mem_insertSorted] at hmem
        rcases hmem with rfl | hmem
        · exact hndCons.1 hz
        · simp only [List.mem_singleton] at hmem
          subst hmem
          exact huNcs (by rw [hcsEq]; exact List.mem_cons_of_mem m0.1 hz)
      have hlastCs : (m0.1 :: rest).getLast (by simp) = x.1 := by
        have h1 : ((m0 :: restL).map Subtype.val).getLast (by simp) =
            ((m0 :: restL).getLast (by simp)).1 :=
          List.getLast_map (by simp)
        have h2 : (m0 :: restL).getLast (by simp) = x := by
          simpa [hL] using hlastL
        rw [h2] at h1
        exact h1
      have hpotLast : potBelow l.1 ((m0.1 :: rest).getLast (by simp)) = true := by
        rw [hlastCs]
        exact potentialBelow_of_potBelow (hS64 l.1 l.2) (hS64 x.1 x.2) hlLast
      have hvis64 : ∀ z ∈ insertSorted m0.1 [u.1], z < 64 := by
        intro z hz
        rw [mem_insertSorted] at hz
        rcases hz with rfl | hz
        · exact hS64 m0.1 m0.2
        · simp only [List.mem_singleton] at hz
          exact hz ▸ hS64 u.1 u.2
      have hvisLen : (insertSorted m0.1 [u.1]).length + 3 ≤ 5 := by
        have := length_insertSorted_le m0.1 [u.1]
        simp at this
        omega
      obtain ⟨cp, hcp, hsub⟩ := checkChainFuel_sound u.1 3 m0.1 (insertSorted m0.1 [u.1]) rest l.1
        hfuel
        (by simp [hcsEq, rest] at hcardUcs ⊢; omega)
        (fun h => hequl (by rw [hcsEq, List.length_cons]; change rest.length + 1 = 5; omega))
        hvis64 hvisLen hlF
        (fun z hz => hcsOs z (by rw [hcsEq]; exact List.mem_cons_of_mem m0.1 hz))
        hrestNvis hndCons.2
        (by simpa [hcsEq, rest] using hchCs)
        hpotLast
      refine ⟨cp, hcp, fun z hz => ?_⟩
      rcases hsub z hz with rfl | hz' | hz'
      · exact l.2
      · exact hcsS z (by rw [hcsEq]; exact List.mem_cons_of_mem m0.1 hz')
      · rw [mem_insertSorted] at hz'
        rcases hz' with rfl | hz'
        · exact m0.2
        · simp only [List.mem_singleton] at hz'
          exact hz' ▸ u.2
  · unfold Ranks.NoFixedPair at hfp
    push_neg at hfp
    obtain ⟨a, b, haFix, hbFix, hab⟩ := hfp
    have haF : a.1 ∈ fixedList := (fixed_iff_mem_fixedList_fin ⟨a.1, hS64 a.1 a.2⟩).mp haFix
    have hbF : b.1 ∈ fixedList := (fixed_iff_mem_fixedList_fin ⟨b.1, hS64 b.1 b.2⟩).mp hbFix
    have hpot : potBelow a.1 b.1 = true :=
      potentialBelow_of_potBelow (hS64 a.1 a.2) (hS64 b.1 b.2) hab
    have hcov : coveredByCores (sortList [a.1, b.1]) = true := by
      have h1 := (List.all_eq_true.mp checkFixedPairs_ok) a.1 haF
      have h2 := (List.all_eq_true.mp h1) b.1 hbF
      simp only [Bool.or_eq_true, Bool.not_eq_true', hpot, Bool.true_eq_false, false_or] at h2
      exact h2
    have hlen : (sortList [a.1, b.1]).length ≤ 6 :=
      (length_sortList_le [a.1, b.1]).trans (by simp)
    have hsubS : ∀ z ∈ sortList [a.1, b.1], z ∈ S := by
      intro z hz
      rw [mem_sortList] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact a.2
      · exact b.2
    obtain ⟨cp, hcp, hsub⟩ := coveredByCores_sound _ hlen (fun z hz => hS64 z (hsubS z hz)) hcov
    exact ⟨cp, hcp, fun z hz => hsubS z (hsub z hz)⟩

/-! ## Stages 2–4: Verification and soundness of the 1,102-node `S₆`-symmetry DAG -/

private def nodeMustPacked : K3Node → ℕ
  | .n6 mp _ => mp
  | .n5 mp _ _ => mp
  | .n4 mp _ _ => mp

private def getNode (tid : ℕ) : K3Node :=
  BinTree.get (.n6 0 0) k3Tree tid

private def checkOneCore (tid : ℕ) (tms : List ℕ) (cp : ℕ) (wits : List ℕ) : Option (List ℕ) :=
  let c := unpackList cp
  let u := mergeSorted tms c
  if u.length ≤ 6 then
    match wits with
    | [] => none
    | w :: rest =>
      let cid := w / 46656
      let sig := w % 46656
      if decide (cid < tid) && isPermCode sig &&
          subList (unpackList (nodeMustPacked (getNode cid))) (sortList (u.map (applyPermMask sig))) then
        some rest
      else none
  else some wits

private theorem checkOneCore_sound (tid : ℕ) (tms : List ℕ) (cp : ℕ) (wits wits' : List ℕ)
    (h : checkOneCore tid tms cp wits = some wits')
    (hlen : (mergeSorted tms (unpackList cp)).length ≤ 6) :
    ∃ cid sig, cid < tid ∧ isPermCode sig = true ∧
      ∀ z ∈ unpackList (nodeMustPacked (getNode cid)),
        z ∈ sortList ((mergeSorted tms (unpackList cp)).map (applyPermMask sig)) := by
  dsimp [checkOneCore] at h
  rw [if_pos hlen] at h
  cases wits with
  | nil => simp at h
  | cons w rest =>
    dsimp only at h
    split_ifs at h with h1
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨w / 46656, w % 46656, h1.1.1, h1.1.2, (subList_iff _ _).mp h1.2⟩

private def checkCoreList (tid : ℕ) (tms : List ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], wits => some wits
  | cp :: rest, wits =>
    match checkOneCore tid tms cp wits with
    | none => none
    | some wits' => checkCoreList tid tms rest wits'

private theorem checkCoreList_sound (tid : ℕ) (tms : List ℕ) (cps wits wits' : List ℕ)
    (h : checkCoreList tid tms cps wits = some wits')
    (cp : ℕ) (hmem : cp ∈ cps) (hlen : (mergeSorted tms (unpackList cp)).length ≤ 6) :
    ∃ cid sig, cid < tid ∧ isPermCode sig = true ∧
      ∀ z ∈ unpackList (nodeMustPacked (getNode cid)),
        z ∈ sortList ((mergeSorted tms (unpackList cp)).map (applyPermMask sig)) := by
  induction cps generalizing wits with
  | nil => cases hmem
  | cons c rest ih =>
    dsimp [checkCoreList] at h
    cases h1 : checkOneCore tid tms c wits with
    | none => simp [h1] at h
    | some w1 =>
      rw [h1] at h
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact checkOneCore_sound tid tms cp wits w1 h1 hlen
      · exact ih w1 h hmem

private def checkCoreBST (tid : ℕ) (tms : List ℕ) : NatBST → List ℕ → Option (List ℕ)
  | .e, wits => some wits
  | .l v, wits => checkOneCore tid tms v wits
  | .n v l r, wits =>
    match checkOneCore tid tms v wits with
    | none => none
    | some wits1 =>
      match checkCoreBST tid tms l wits1 with
      | none => none
      | some wits2 => checkCoreBST tid tms r wits2

private theorem checkCoreBST_sound (tid : ℕ) (tms : List ℕ) (t : NatBST) (wits wits' : List ℕ)
    (h : checkCoreBST tid tms t wits = some wits')
    (cp : ℕ) (hmem : t.contains cp = true)
    (hlen : (mergeSorted tms (unpackList cp)).length ≤ 6) :
    ∃ cid sig, cid < tid ∧ isPermCode sig = true ∧
      ∀ z ∈ unpackList (nodeMustPacked (getNode cid)),
        z ∈ sortList ((mergeSorted tms (unpackList cp)).map (applyPermMask sig)) := by
  induction t generalizing wits wits' with
  | e => simp [NatBST.contains] at hmem
  | l v =>
    simp only [NatBST.contains, beq_iff_eq] at hmem
    subst hmem
    exact checkOneCore_sound tid tms _ wits wits' h hlen
  | n v l r ihl ihr =>
    dsimp [checkCoreBST] at h
    cases h0 : checkOneCore tid tms v wits with
    | none => simp [h0] at h
    | some wits1 =>
      rw [h0] at h
      dsimp only at h
      cases h1 : checkCoreBST tid tms l wits1 with
      | none => simp [h1] at h
      | some wits2 =>
        rw [h1] at h
        dsimp only at h
        simp only [NatBST.contains] at hmem
        split_ifs at hmem with heq hlt
        · have hcv : cp = v := beq_iff_eq.mp heq
          subst hcv
          exact checkOneCore_sound tid tms _ wits wits1 h0 hlen
        · exact ihl wits1 wits2 h1 hmem
        · exact ihr wits2 wits' h hmem

private def checkNode (tid : ℕ) : Bool :=
  match getNode tid with
  | .n6 mustP piTp =>
    let ms := unpackList mustP
    let pi := piTp / 64
    let tp := piTp % 64
    isPermCode pi && isStrictSorted ms && (ms.length == 6) &&
      checkListComp (sortList (ms.map (applyPermMask pi))) tp
  | .n5 mustP piT5 fails =>
    let ms := unpackList mustP
    let pi := piT5 / 32
    let t5 := piT5 % 32
    let tms := sortList (ms.map (applyPermMask pi))
    let cs5 := mapComps tms t5
    isPermCode pi && isStrictSorted ms && (ms.length == 5) &&
      checkListComp tms t5 &&
      (List.range 64).all (fun x =>
        memNat x tms ||
        cs5.all (fun c5 => noConflictPair c5 (compSingle x false)) ||
        cs5.all (fun c5 => noConflictPair c5 (compSingle x true)) ||
        fails.any (fun fw =>
          let fx := fw / 2985984
          let tx := (fw / 46656) % 64
          let pix := fw % 46656
          fx == x && isPermCode pix &&
            checkListComp (sortList ((insertSorted x tms).map (applyPermMask pix))) tx))
  | .n4 mustP pi wits =>
    let ms := unpackList mustP
    let tms := sortList (ms.map (applyPermMask pi))
    isPermCode pi && isStrictSorted ms && decide (ms.length ≤ 4) &&
      match checkCoreList tid tms coresSmallPacked wits with
      | none => false
      | some w1 =>
        match checkCoreBST tid tms coresBigTree w1 with
        | none => false
        | some _ => true

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 => checkNode start && checkRange (start + 1) count

private theorem checkRange_sound :
    ∀ (count start tid : ℕ),
      checkRange start count = true → start ≤ tid → tid < start + count → checkNode tid = true := by
  intro count
  induction count with
  | zero => intro start tid _ h1 h2; omega
  | succ count ih =>
    intro start tid h h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : tid = start
    · subst heq; exact h.1
    · exact ih (start + 1) tid h.2 (by omega) (by omega)

/-! ### Kernel verification of all 1,102 DAG nodes (in balanced chunks) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n6_1 : checkRange 0 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n6_2 : checkRange 200 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n6_3 : checkRange 400 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n6_4 : checkRange 600 198 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_1 : checkRange 798 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_2 : checkRange 829 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_3 : checkRange 860 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_4 : checkRange 891 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_5 : checkRange 922 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_6 : checkRange 953 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem check_n5_7 : checkRange 984 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_1 : checkRange 1011 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_2 : checkRange 1020 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_3 : checkRange 1029 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_4 : checkRange 1038 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_5 : checkRange 1047 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_6 : checkRange 1056 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_7 : checkRange 1065 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_8 : checkRange 1074 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_9 : checkRange 1083 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_10 : checkRange 1092 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_n4_root : checkRange 1101 1 = true := by decide +kernel

private theorem checkNode_all {tid : ℕ} (htid : tid < 1102) : checkNode tid = true := by
  by_cases h1 : tid < 200
  · exact checkRange_sound 200 0 tid check_n6_1 (by omega) (by omega)
  by_cases h2 : tid < 400
  · exact checkRange_sound 200 200 tid check_n6_2 (by omega) (by omega)
  by_cases h3 : tid < 600
  · exact checkRange_sound 200 400 tid check_n6_3 (by omega) (by omega)
  by_cases h4 : tid < 798
  · exact checkRange_sound 198 600 tid check_n6_4 (by omega) (by omega)
  by_cases h5 : tid < 829
  · exact checkRange_sound 31 798 tid check_n5_1 (by omega) (by omega)
  by_cases h6 : tid < 860
  · exact checkRange_sound 31 829 tid check_n5_2 (by omega) (by omega)
  by_cases h7 : tid < 891
  · exact checkRange_sound 31 860 tid check_n5_3 (by omega) (by omega)
  by_cases h8 : tid < 922
  · exact checkRange_sound 31 891 tid check_n5_4 (by omega) (by omega)
  by_cases h9 : tid < 953
  · exact checkRange_sound 31 922 tid check_n5_5 (by omega) (by omega)
  by_cases h10 : tid < 984
  · exact checkRange_sound 31 953 tid check_n5_6 (by omega) (by omega)
  by_cases h11 : tid < 1011
  · exact checkRange_sound 27 984 tid check_n5_7 (by omega) (by omega)
  by_cases h12 : tid < 1020
  · exact checkRange_sound 9 1011 tid check_n4_1 (by omega) (by omega)
  by_cases h13 : tid < 1029
  · exact checkRange_sound 9 1020 tid check_n4_2 (by omega) (by omega)
  by_cases h14 : tid < 1038
  · exact checkRange_sound 9 1029 tid check_n4_3 (by omega) (by omega)
  by_cases h15 : tid < 1047
  · exact checkRange_sound 9 1038 tid check_n4_4 (by omega) (by omega)
  by_cases h16 : tid < 1056
  · exact checkRange_sound 9 1047 tid check_n4_5 (by omega) (by omega)
  by_cases h17 : tid < 1065
  · exact checkRange_sound 9 1056 tid check_n4_6 (by omega) (by omega)
  by_cases h18 : tid < 1074
  · exact checkRange_sound 9 1065 tid check_n4_7 (by omega) (by omega)
  by_cases h19 : tid < 1083
  · exact checkRange_sound 9 1074 tid check_n4_8 (by omega) (by omega)
  by_cases h20 : tid < 1092
  · exact checkRange_sound 9 1083 tid check_n4_9 (by omega) (by omega)
  by_cases h21 : tid < 1101
  · exact checkRange_sound 9 1092 tid check_n4_10 (by omega) (by omega)
  exact checkRange_sound 1 1101 tid check_n4_root (by omega) (by omega)

private def NodeValid (tid : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ m ∈ S, m < 64) → S.card ≤ 6 →
    (∀ x ∈ unpackList (nodeMustPacked (getNode tid)), x ∈ S) →
    HasFeasiblePairing S

private theorem nodeValid_all : ∀ tid : ℕ, tid < 1102 → NodeValid tid := by
  intro tid
  induction tid using Nat.strong_induction_on with
  | h tid ih =>
    intro htid S hS64 hScard hMust
    have hchk : checkNode tid = true := checkNode_all htid
    dsimp [checkNode] at hchk
    cases hnd : getNode tid with
    | n6 mustP piTp =>
      rw [hnd] at hchk
      dsimp only at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨hpi, hss⟩, hlen⟩, hchk6⟩ := hchk
      let ms := unpackList mustP
      have hmsMust : ∀ x ∈ ms, x ∈ S := by
        intro x hx; exact hMust x (by simpa [hnd, nodeMustPacked, ms] using hx)
      have hmsNd : ms.Nodup := nodup_of_pairwise_lt (isStrictSorted_sound ms hss).2
      have hmsSub : ms.toFinset ⊆ S := fun x hx => hmsMust x (List.mem_toFinset.mp hx)
      have hmsCard : ms.toFinset.card = 6 := (toFinset_card_eq_length hmsNd).trans hlen
      have hEqS : ms.toFinset = S := Finset.eq_of_subset_of_card_le hmsSub (by omega)
      let pi := piTp / 64
      let tp := piTp % 64
      let tms := sortList (ms.map (applyPermMask pi))
      let S' := S.image (applyPermMask pi)
      have hS'64 : ∀ m ∈ S', m < 64 := by
        intro m hm
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
        exact applyPermMask_lt pi x
      have hS'Sub : ∀ m ∈ S', m ∈ tms := by
        intro m hm
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hm
        have hxMs : x ∈ ms := List.mem_toFinset.mp (hEqS.symm ▸ hxS)
        exact (mem_sortList _ _).mpr (List.mem_map.mpr ⟨x, hxMs, rfl⟩)
      exact hasFeasiblePairing_of_perm pi hpi S
        (feasible_p0_of_checkListComp S' hS'64 tms (nodup_sortList _) hS'Sub tp hchk6)
    | n5 mustP piT5 fails =>
      rw [hnd] at hchk
      dsimp only at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hpi, hss⟩, hlen⟩, hchk5⟩, hall64⟩ := hchk
      let ms := unpackList mustP
      let pi := piT5 / 32
      let t5 := piT5 % 32
      let tms := sortList (ms.map (applyPermMask pi))
      let S' := S.image (applyPermMask pi)
      have hmsMust : ∀ x ∈ ms, x ∈ S := by
        intro x hx; exact hMust x (by simpa [hnd, nodeMustPacked, ms] using hx)
      have hmsInfo := isStrictSorted_sound ms hss
      have hmsNd : ms.Nodup := nodup_of_pairwise_lt hmsInfo.2
      have hmsCard : ms.toFinset.card = 5 := (toFinset_card_eq_length hmsNd).trans hlen
      have hS'64 : ∀ m ∈ S', m < 64 := by
        intro m hm
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
        exact applyPermMask_lt pi x
      have hS'card : S'.card ≤ 6 := by
        rw [Finset.card_image_of_injOn (applyPermMask_injOn pi hpi hS64)]
        exact hScard
      have htmsEqImg : tms.toFinset = ms.toFinset.image (applyPermMask pi) := by
        ext y
        simp only [List.mem_toFinset, Finset.mem_image, tms, mem_sortList, List.mem_map]
      have htmsSub : tms.toFinset ⊆ S' := by
        rw [htmsEqImg]
        exact Finset.image_subset_image (fun x hx => hmsMust x (List.mem_toFinset.mp hx))
      have htmsCard : tms.toFinset.card = 5 := by
        rw [htmsEqImg, Finset.card_image_of_injOn (applyPermMask_injOn pi hpi
          (fun x hx => hmsInfo.1 x (List.mem_toFinset.mp hx)))]
        exact hmsCard
      apply hasFeasiblePairing_of_perm pi hpi S
      by_cases hEq : S' = tms.toFinset
      · exact feasible_p0_of_checkListComp S' hS'64 tms (nodup_sortList _)
          (fun m hm => List.mem_toFinset.mp (hEq ▸ hm)) t5 hchk5
      · have hex : ∃ x ∈ S', x ∉ tms.toFinset := by
          by_contra hn
          push_neg at hn
          exact hEq (Finset.Subset.antisymm (fun x hx => hn x hx) htmsSub)
        obtain ⟨x, hxS', hxNotF⟩ := hex
        have hxNot : x ∉ tms := fun h => hxNotF (List.mem_toFinset.mpr h)
        have hinsSub : insert x tms.toFinset ⊆ S' := Finset.insert_subset_iff.mpr ⟨hxS', htmsSub⟩
        have hinsCard : (insert x tms.toFinset).card = 6 := by
          rw [Finset.card_insert_of_notMem hxNotF, htmsCard]
        have hS'Eq : S' = insert x tms.toFinset :=
          (Finset.eq_of_subset_of_card_le hinsSub (by omega)).symm
        have hx64 : x < 64 := hS'64 x hxS'
        have hcase := (List.all_eq_true.mp hall64) x (List.mem_range.mpr hx64)
        simp only [Bool.or_eq_true] at hcase
        rcases hcase with ((hmem | hf0) | hf1) | hfail
        · exact False.elim (hxNot ((memNat_iff x tms).mp hmem))
        · exact feasible_p0_of_extend_t5 S' hS'64 tms (nodup_sortList _) t5 x hxNot hS'Eq hchk5
            false hf0
        · exact feasible_p0_of_extend_t5 S' hS'64 tms (nodup_sortList _) t5 x hxNot hS'Eq hchk5
            true hf1
        · obtain ⟨fw, _, hfw⟩ := List.any_eq_true.mp hfail
          rw [Bool.and_eq_true, Bool.and_eq_true] at hfw
          obtain ⟨⟨_, hpix⟩, hchk6⟩ := hfw
          let pix := fw % 46656
          let tx := (fw / 46656) % 64
          let S'' := S'.image (applyPermMask pix)
          have hS''64 : ∀ m ∈ S'', m < 64 := by
            intro m hm
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
            exact applyPermMask_lt pix y
          have hS''Sub : ∀ m ∈ S'', m ∈ sortList ((insertSorted x tms).map (applyPermMask pix)) := by
            intro m hm
            obtain ⟨y, hyS', rfl⟩ := Finset.mem_image.mp hm
            rw [hS'Eq, Finset.mem_insert, List.mem_toFinset] at hyS'
            have hyIns : y ∈ insertSorted x tms := (mem_insertSorted x y tms).mpr hyS'
            exact (mem_sortList _ _).mpr (List.mem_map.mpr ⟨y, hyIns, rfl⟩)
          exact hasFeasiblePairing_of_perm pix hpix S'
            (feasible_p0_of_checkListComp S'' hS''64 _ (nodup_sortList _) hS''Sub tx hchk6)
    | n4 mustP pi wits =>
      rw [hnd] at hchk
      dsimp only at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hpi, _⟩, _⟩, hcore⟩ := hchk
      let ms := unpackList mustP
      let tms := sortList (ms.map (applyPermMask pi))
      change (match checkCoreList tid tms coresSmallPacked wits with
        | none => false
        | some w1 =>
          match checkCoreBST tid tms coresBigTree w1 with
          | none => false
          | some _ => true) = true at hcore
      cases hc1 : checkCoreList tid tms coresSmallPacked wits with
      | none => rw [hc1] at hcore; simp at hcore
      | some w1 =>
        rw [hc1] at hcore
        dsimp only at hcore
        cases hc2 : checkCoreBST tid tms coresBigTree w1 with
        | none => rw [hc2] at hcore; simp at hcore
        | some w2 =>
          let S' := S.image (applyPermMask pi)
          have hS'64 : ∀ m ∈ S', m < 64 := by
            intro m hm
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
            exact applyPermMask_lt pi x
          have hS'card : S'.card ≤ 6 := by
            rw [Finset.card_image_of_injOn (applyPermMask_injOn pi hpi hS64)]
            exact hScard
          have htmsS' : ∀ y ∈ tms, y ∈ S' := by
            intro y hy
            obtain ⟨x, hxMs, rfl⟩ := List.mem_map.mp ((mem_sortList _ _).mp hy)
            exact Finset.mem_image_of_mem (applyPermMask pi)
              (hMust x (by simpa [hnd, nodeMustPacked, ms] using hxMs))
          apply hasFeasiblePairing_of_perm pi hpi S
          by_cases hFeas : Ranks.Feasible (fun m : S' => rowP0 m.1)
          · exact ⟨p0Equiv, hFeas⟩
          · obtain ⟨cp, hcp, hcpS'⟩ := exists_core_of_not_feasible_p0 S' hS'64 hS'card hFeas
            let u := mergeSorted tms (unpackList cp)
            have huNd : u.Nodup :=
              nodup_of_pairwise_lt (pairwise_lt_mergeSorted tms (core_pairwise_lt hcp))
            have huS' : ∀ y ∈ u, y ∈ S' := by
              intro y hy
              rcases (mem_mergeSorted y tms (unpackList cp)).mp hy with hy' | hy'
              · exact htmsS' y hy'
              · exact hcpS' y hy'
            have huLen : u.length ≤ 6 := by
              have hle := Finset.card_le_card (show u.toFinset ⊆ S' from
                fun y hy => huS' y (List.mem_toFinset.mp hy))
              rw [toFinset_card_eq_length huNd] at hle
              exact hle.trans hS'card
            have hstep : ∃ cid sig, cid < tid ∧ isPermCode sig = true ∧
                ∀ z ∈ unpackList (nodeMustPacked (getNode cid)),
                  z ∈ sortList (u.map (applyPermMask sig)) := by
              rcases hcp with hsmall | hbig
              · exact checkCoreList_sound tid tms coresSmallPacked wits w1 hc1 cp hsmall huLen
              · exact checkCoreBST_sound tid tms coresBigTree w1 w2 hc2 cp hbig huLen
            obtain ⟨cid, sig, hcid, hsig, hcm⟩ := hstep
            let S'' := S'.image (applyPermMask sig)
            have hS''64 : ∀ m ∈ S'', m < 64 := by
              intro m hm
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
              exact applyPermMask_lt sig y
            have hS''card : S''.card ≤ 6 := by
              rw [Finset.card_image_of_injOn (applyPermMask_injOn sig hsig hS'64)]
              exact hS'card
            have hS''Must : ∀ z ∈ unpackList (nodeMustPacked (getNode cid)), z ∈ S'' := by
              intro z hz
              have hzMap : z ∈ u.map (applyPermMask sig) := (mem_sortList _ _).mp (hcm z hz)
              obtain ⟨y, hyU, rfl⟩ := List.mem_map.mp hzMap
              exact Finset.mem_image_of_mem (applyPermMask sig) (huS' y hyU)
            exact hasFeasiblePairing_of_perm sig hsig S'
              (ih cid hcid (Nat.lt_trans hcid htid) S'' hS''64 hS''card hS''Must)

private theorem root_must_empty : unpackList (nodeMustPacked (getNode k3RootId)) = [] := by
  decide +kernel

theorem exists_feasible_three (S : Finset ℕ) (hS64 : ∀ m ∈ S, m < 64) (hScard : S.card ≤ 6) :
    HasFeasiblePairing S :=
  nodeValid_all k3RootId (by decide) S hS64 hScard (by rw [root_must_empty]; simp)

theorem matrix_representable3 (M : Fin 6 → Fin 6 → Bool) :
    Crown.KRepresentable (matrixGraph M) 3 := by
  classical
  let col : Fin 6 → ℕ := fun b => bitsToMask (fun a => M a b)
  let S : Finset ℕ := Finset.univ.image col
  have hS64 : ∀ m ∈ S, m < 64 := by
    intro m hm
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm
    exact bitsToMask_lt (fun a => M a b)
  have hScard : S.card ≤ 6 := Finset.card_image_le.trans (by simp)
  obtain ⟨p, r, hr, hn⟩ := exists_feasible_three S hS64 hScard
  let lift : Fin 6 → S := fun b => ⟨col b, Finset.mem_image_of_mem col (Finset.mem_univ b)⟩
  apply Crown.PairingWords.of_feasible (by decide) p M
  refine ⟨fun b => r (lift b), fun b => ?_, fun b c => hn (lift b) (lift c)⟩
  have hrow : Orientations.row (Crown.PairingWords.neighbours p M b) (fun _ => false) =
      (fun i : Fin 3 => Orientations.entry
        (maskBits (lift b).1 (p (i, false)), maskBits (lift b).1 (p (i, true))) false) := by
    funext i
    simp only [Orientations.row, Crown.PairingWords.neighbours, lift, col, maskBits_bitsToMask]
  dsimp only
  rw [hrow]
  exact hr (lift b)

end Crown.BalancedThree

namespace Crown.BalancedAll

theorem balanced_cases : Crown.GraphAssembly.BalancedCases := by
  intro k hk M
  by_cases h8 : 8 ≤ k
  · exact Crown.BalancedLarge.matrix_representable k h8 M
  · interval_cases k
    · exact Crown.BalancedThree.matrix_representable3 M
    · exact Crown.BalancedMid.matrix_representable4 M
    · exact Crown.BalancedMid.matrix_representable5 M
    · exact Crown.BalancedMid.matrix_representable6 M
    · exact Crown.BalancedMid.matrix_representable7 M

end Crown.BalancedAll

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1.H3 := by
  intro n V instV instD G hn hcard hb
  obtain ⟨k, hk, w, hw⟩ := Crown.GraphAssembly.graph_bound
    Crown.BalancedAll.balanced_cases Crown.OddGraphs.five_seven G hb (by omega)
  refine ⟨k, hw.1, ?_, w, hw.2⟩
  have hceil : Crown.quarterCeil (Fintype.card V) = (n + 1) / 2 := by
    dsimp [Crown.quarterCeil]
    omega
  omega
