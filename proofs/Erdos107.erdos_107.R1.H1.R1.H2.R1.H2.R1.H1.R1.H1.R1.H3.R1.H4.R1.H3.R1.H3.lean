import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3`

Direct kernel-checked term-mode RUP refutation (157 learned clauses, 5821
unit-propagation steps) showing that no 16-element rank-3 signotope satisfying the case hypotheses
can avoid `cupCap6`. Uses no `native_decide`, no `sorry`, default heartbeats, and standard axioms only.
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

private def Mono (h : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (h a b c = h a c d → h a b d = h a b c) ∧
    (h a b d = h b c d → h a c d = h a b d) ∧
    (h a b c = h b c d → h a b d = h a b c)

private def CupCap6 (h : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private lemma mono_of_packet {h : C} (hp : Packet h) : Mono h := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private structure Ctx where
  h : C
  hm : Mono h
  hnc : ¬ CupCap6 h
  p0 : h 6 7 8 = false
  p1 : h 7 8 9 = false
  p2 : h 5 6 7 = true
  p3 : h 8 9 10 = true
  p4 : ¬ (h 12 13 14 = true ∧ h 10 11 12 = true)
  p5 : ¬ (h 12 13 14 = true)
  p6 : h 6 9 11 = true
  p7 : ¬ (h 1 2 3 = true ∧ h 11 13 14 = true)
  p8 : ¬ (h 1 2 3 = true)
  p9 : ¬ (h 7 8 11 = true)
  p10 : ¬ (h 5 6 9 = true ∧ h 11 13 14 = true)
  p11 : ¬ (h 5 6 9 = true)
  p12 : h 7 8 10 = true
  p13 : ¬ (h 2 5 6 = true ∧ h 3 5 6 = true)
  p14 : ¬ (h 2 5 6 = true)
  p15 : h 5 7 8 = true

private abbrev T (g : Ctx) (a b c : Fin 16) : Prop := g.h a b c = true
private abbrev F (g : Ctx) (a b c : Fin 16) : Prop := g.h a b c = false

private lemma t {b : Bool} (h : b = false → False) : b = true := Bool.eq_true_of_not_eq_false h
private lemma f {b : Bool} (h : b = true → False) : b = false := Bool.eq_false_of_not_eq_true h

private lemma m1F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : F g a b c) (h2 : F g a c d) (h1 : T g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m1T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : T g a b c) (h2 : T g a c d) (h1 : F g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).1 (h0.trans h2.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m2F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : F g a b d) (h3 : F g b c d) (h2 : T g a c d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m2T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : T g a b d) (h3 : T g b c d) (h2 : F g a c d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.1 (h1.trans h3.symm)
  rw [h1, h2] at this; exact Bool.noConfusion this

private lemma m3F (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : F g a b c) (h3 : F g b c d) (h1 : T g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma m3T (g : Ctx) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h0 : T g a b c) (h3 : T g b c d) (h1 : F g a b d) : False := by
  have := (g.hm a b c d hab hbc hcd).2.2 (h0.trans h3.symm)
  rw [h0, h1] at this; exact Bool.noConfusion this

private lemma k5 (g : Ctx) (a b c d e : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : T g a b c) (h2 : T g b c d) (h3 : T g c d e) : False :=
  g.hnc (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, h1, h2, h3⟩)

private lemma k6 (g : Ctx) (a b c d e f : Fin 16)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : F g a b c) (h2 : F g b c d) (h3 : F g c d e) (h4 : F g d e f) : False :=
  g.hnc (Or.inr (Or.inl ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩))

private lemma j44 (g : Ctx) (a b x y u v : Fin 16)
    (hax : a < x) (hxy : x < y) (hyb : y < b) (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : T g a x y) (h2 : T g x y b) (h3 : F g a u v) (h4 : F g u v b) : False :=
  g.hnc (Or.inr (Or.inr (Or.inl ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, h1, h2, h3, h4⟩)))

private lemma j35 (g : Ctx) (a b x u v w : Fin 16)
    (hax : a < x) (hxb : x < b) (hau : a < u) (huv : u < v) (hvw : v < w) (hwb : w < b)
    (h1 : T g a x b) (h2 : F g a u v) (h3 : F g u v w) (h4 : F g v w b) : False :=
  g.hnc (Or.inr (Or.inr (Or.inr ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, h1, h2, h3, h4⟩)))

private lemma hu0_0 (g : Ctx) (x : T g 6 7 8) : False := Bool.noConfusion (x.symm.trans g.p0)
private lemma hu1_0 (g : Ctx) (x : T g 7 8 9) : False := Bool.noConfusion (x.symm.trans g.p1)
private lemma hu2_0 (g : Ctx) (x : F g 5 6 7) : False := Bool.noConfusion (x.symm.trans g.p2)
private lemma hu3_0 (g : Ctx) (x : F g 8 9 10) : False := Bool.noConfusion (x.symm.trans g.p3)
private lemma hn4 (g : Ctx) (x0 : T g 12 13 14) (x1 : T g 10 11 12) : False := g.p4 ⟨x0, x1⟩
private lemma hn5 (g : Ctx) (x0 : T g 12 13 14) : False := g.p5 x0
private lemma hu6_0 (g : Ctx) (x : F g 6 9 11) : False := Bool.noConfusion (x.symm.trans g.p6)
private lemma hn7 (g : Ctx) (x0 : T g 1 2 3) (x1 : T g 11 13 14) : False := g.p7 ⟨x0, x1⟩
private lemma hn8 (g : Ctx) (x0 : T g 1 2 3) : False := g.p8 x0
private lemma hn9 (g : Ctx) (x0 : T g 7 8 11) : False := g.p9 x0
private lemma hn10 (g : Ctx) (x0 : T g 5 6 9) (x1 : T g 11 13 14) : False := g.p10 ⟨x0, x1⟩
private lemma hn11 (g : Ctx) (x0 : T g 5 6 9) : False := g.p11 x0
private lemma hu12_0 (g : Ctx) (x : F g 7 8 10) : False := Bool.noConfusion (x.symm.trans g.p12)
private lemma hn13 (g : Ctx) (x0 : T g 2 5 6) (x1 : T g 3 5 6) : False := g.p13 ⟨x0, x1⟩
private lemma hn14 (g : Ctx) (x0 : T g 2 5 6) : False := g.p14 x0
private lemma hu15_0 (g : Ctx) (x : F g 5 7 8) : False := Bool.noConfusion (x.symm.trans g.p15)

private lemma l0_1 : (0 : Fin 16) < 1 := by omega
private lemma l0_2 : (0 : Fin 16) < 2 := by omega
private lemma l0_3 : (0 : Fin 16) < 3 := by omega
private lemma l0_4 : (0 : Fin 16) < 4 := by omega
private lemma l0_5 : (0 : Fin 16) < 5 := by omega
private lemma l0_6 : (0 : Fin 16) < 6 := by omega
private lemma l0_9 : (0 : Fin 16) < 9 := by omega
private lemma l1_2 : (1 : Fin 16) < 2 := by omega
private lemma l1_3 : (1 : Fin 16) < 3 := by omega
private lemma l1_4 : (1 : Fin 16) < 4 := by omega
private lemma l1_5 : (1 : Fin 16) < 5 := by omega
private lemma l1_6 : (1 : Fin 16) < 6 := by omega
private lemma l1_8 : (1 : Fin 16) < 8 := by omega
private lemma l1_9 : (1 : Fin 16) < 9 := by omega
private lemma l1_12 : (1 : Fin 16) < 12 := by omega
private lemma l2_3 : (2 : Fin 16) < 3 := by omega
private lemma l2_4 : (2 : Fin 16) < 4 := by omega
private lemma l2_5 : (2 : Fin 16) < 5 := by omega
private lemma l2_6 : (2 : Fin 16) < 6 := by omega
private lemma l2_7 : (2 : Fin 16) < 7 := by omega
private lemma l2_9 : (2 : Fin 16) < 9 := by omega
private lemma l3_4 : (3 : Fin 16) < 4 := by omega
private lemma l3_5 : (3 : Fin 16) < 5 := by omega
private lemma l3_6 : (3 : Fin 16) < 6 := by omega
private lemma l3_7 : (3 : Fin 16) < 7 := by omega
private lemma l3_8 : (3 : Fin 16) < 8 := by omega
private lemma l3_9 : (3 : Fin 16) < 9 := by omega
private lemma l3_10 : (3 : Fin 16) < 10 := by omega
private lemma l3_11 : (3 : Fin 16) < 11 := by omega
private lemma l3_12 : (3 : Fin 16) < 12 := by omega
private lemma l3_14 : (3 : Fin 16) < 14 := by omega
private lemma l4_5 : (4 : Fin 16) < 5 := by omega
private lemma l4_6 : (4 : Fin 16) < 6 := by omega
private lemma l4_7 : (4 : Fin 16) < 7 := by omega
private lemma l4_8 : (4 : Fin 16) < 8 := by omega
private lemma l4_9 : (4 : Fin 16) < 9 := by omega
private lemma l4_10 : (4 : Fin 16) < 10 := by omega
private lemma l4_11 : (4 : Fin 16) < 11 := by omega
private lemma l4_12 : (4 : Fin 16) < 12 := by omega
private lemma l4_14 : (4 : Fin 16) < 14 := by omega
private lemma l5_6 : (5 : Fin 16) < 6 := by omega
private lemma l5_7 : (5 : Fin 16) < 7 := by omega
private lemma l5_8 : (5 : Fin 16) < 8 := by omega
private lemma l5_9 : (5 : Fin 16) < 9 := by omega
private lemma l5_10 : (5 : Fin 16) < 10 := by omega
private lemma l5_11 : (5 : Fin 16) < 11 := by omega
private lemma l5_12 : (5 : Fin 16) < 12 := by omega
private lemma l6_7 : (6 : Fin 16) < 7 := by omega
private lemma l6_8 : (6 : Fin 16) < 8 := by omega
private lemma l6_9 : (6 : Fin 16) < 9 := by omega
private lemma l6_10 : (6 : Fin 16) < 10 := by omega
private lemma l6_11 : (6 : Fin 16) < 11 := by omega
private lemma l6_12 : (6 : Fin 16) < 12 := by omega
private lemma l6_13 : (6 : Fin 16) < 13 := by omega
private lemma l7_8 : (7 : Fin 16) < 8 := by omega
private lemma l7_9 : (7 : Fin 16) < 9 := by omega
private lemma l7_10 : (7 : Fin 16) < 10 := by omega
private lemma l7_11 : (7 : Fin 16) < 11 := by omega
private lemma l7_12 : (7 : Fin 16) < 12 := by omega
private lemma l7_13 : (7 : Fin 16) < 13 := by omega
private lemma l8_9 : (8 : Fin 16) < 9 := by omega
private lemma l8_10 : (8 : Fin 16) < 10 := by omega
private lemma l8_11 : (8 : Fin 16) < 11 := by omega
private lemma l8_12 : (8 : Fin 16) < 12 := by omega
private lemma l8_13 : (8 : Fin 16) < 13 := by omega
private lemma l9_10 : (9 : Fin 16) < 10 := by omega
private lemma l9_11 : (9 : Fin 16) < 11 := by omega
private lemma l9_12 : (9 : Fin 16) < 12 := by omega
private lemma l9_13 : (9 : Fin 16) < 13 := by omega
private lemma l9_14 : (9 : Fin 16) < 14 := by omega
private lemma l9_15 : (9 : Fin 16) < 15 := by omega
private lemma l10_11 : (10 : Fin 16) < 11 := by omega
private lemma l10_12 : (10 : Fin 16) < 12 := by omega
private lemma l10_13 : (10 : Fin 16) < 13 := by omega
private lemma l10_14 : (10 : Fin 16) < 14 := by omega
private lemma l10_15 : (10 : Fin 16) < 15 := by omega
private lemma l11_12 : (11 : Fin 16) < 12 := by omega
private lemma l11_13 : (11 : Fin 16) < 13 := by omega
private lemma l11_14 : (11 : Fin 16) < 14 := by omega
private lemma l11_15 : (11 : Fin 16) < 15 := by omega
private lemma l12_13 : (12 : Fin 16) < 13 := by omega
private lemma l12_14 : (12 : Fin 16) < 14 := by omega
private lemma l12_15 : (12 : Fin 16) < 15 := by omega
private lemma l13_14 : (13 : Fin 16) < 14 := by omega
private lemma l13_15 : (13 : Fin 16) < 15 := by omega
private lemma l14_15 : (14 : Fin 16) < 15 := by omega

private lemma o0 (g:Ctx):F g 0 1 2→F g 0 2 3→T g 0 1 3→False:=m1F g 0 1 2 3 l0_1 l1_2 l2_3
private lemma o1 (g:Ctx):F g 0 1 2→F g 1 2 3→T g 0 1 3→False:=m3F g 0 1 2 3 l0_1 l1_2 l2_3
private lemma o2 (g:Ctx):F g 0 1 2→F g 1 2 4→T g 0 1 4→False:=m3F g 0 1 2 4 l0_1 l1_2 l2_4
private lemma o3 (g:Ctx):T g 0 2 3→T g 2 3 4→F g 0 2 4→False:=m3T g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o4 (g:Ctx):T g 0 2 3→T g 2 3 5→F g 0 2 5→False:=m3T g 0 2 3 5 l0_2 l2_3 l3_5
private lemma o5 (g:Ctx):T g 0 2 3→T g 2 3 7→F g 0 2 7→False:=m3T g 0 2 3 7 l0_2 l2_3 l3_7
private lemma o6 (g:Ctx):F g 0 2 3→F g 2 3 9→T g 0 2 9→False:=m3F g 0 2 3 9 l0_2 l2_3 l3_9
private lemma o7 (g:Ctx):T g 0 2 4→T g 2 4 5→F g 0 2 5→False:=m3T g 0 2 4 5 l0_2 l2_4 l4_5
private lemma o8 (g:Ctx):F g 0 2 6→F g 0 6 9→T g 0 2 9→False:=m1F g 0 2 6 9 l0_2 l2_6 l6_9
private lemma o9 (g:Ctx):F g 0 3 4→F g 0 4 9→T g 0 3 9→False:=m1F g 0 3 4 9 l0_3 l3_4 l4_9
private lemma o10 (g:Ctx):F g 0 3 6→F g 0 6 9→T g 0 3 9→False:=m1F g 0 3 6 9 l0_3 l3_6 l6_9
private lemma o11 (g:Ctx):F g 0 3 6→F g 3 6 9→T g 0 3 9→False:=m3F g 0 3 6 9 l0_3 l3_6 l6_9
private lemma o12 (g:Ctx):F g 0 3 6→F g 3 6 12→T g 0 3 12→False:=m3F g 0 3 6 12 l0_3 l3_6 l6_12
private lemma o13 (g:Ctx):T g 0 3 11→T g 3 9 11→F g 0 9 11→False:=m2T g 0 3 9 11 l0_3 l3_9 l9_11
private lemma o14 (g:Ctx):F g 0 3 9→F g 3 9 12→T g 0 3 12→False:=m3F g 0 3 9 12 l0_3 l3_9 l9_12
private lemma o15 (g:Ctx):F g 0 3 11→F g 3 11 12→T g 0 3 12→False:=m3F g 0 3 11 12 l0_3 l3_11 l11_12
private lemma o16 (g:Ctx):T g 0 5 6→T g 0 6 7→F g 0 5 7→False:=m1T g 0 5 6 7 l0_5 l5_6 l6_7
private lemma o17 (g:Ctx):T g 0 5 6→T g 5 6 7→F g 0 5 7→False:=m3T g 0 5 6 7 l0_5 l5_6 l6_7
private lemma o18 (g:Ctx):F g 0 5 9→F g 5 6 9→T g 0 6 9→False:=m2F g 0 5 6 9 l0_5 l5_6 l6_9
private lemma o19 (g:Ctx):F g 0 5 6→F g 5 6 9→T g 0 5 9→False:=m3F g 0 5 6 9 l0_5 l5_6 l6_9
private lemma o20 (g:Ctx):F g 0 5 7→F g 5 7 9→T g 0 5 9→False:=m3F g 0 5 7 9 l0_5 l5_7 l7_9
private lemma o21 (g:Ctx):F g 1 2 3→F g 1 3 4→T g 1 2 4→False:=m1F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o22 (g:Ctx):F g 1 2 3→F g 2 3 4→T g 1 2 4→False:=m3F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o23 (g:Ctx):F g 1 2 3→F g 1 3 5→T g 1 2 5→False:=m1F g 1 2 3 5 l1_2 l2_3 l3_5
private lemma o24 (g:Ctx):F g 1 2 3→F g 1 3 6→T g 1 2 6→False:=m1F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o25 (g:Ctx):F g 1 2 3→F g 2 3 6→T g 1 2 6→False:=m3F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o26 (g:Ctx):F g 1 2 3→F g 1 3 7→T g 1 2 7→False:=m1F g 1 2 3 7 l1_2 l2_3 l3_7
private lemma o27 (g:Ctx):F g 1 2 9→F g 2 3 9→T g 1 3 9→False:=m2F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o28 (g:Ctx):F g 1 2 3→F g 2 3 9→T g 1 2 9→False:=m3F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o29 (g:Ctx):F g 1 2 12→F g 2 3 12→T g 1 3 12→False:=m2F g 1 2 3 12 l1_2 l2_3 l3_12
private lemma o30 (g:Ctx):F g 1 2 3→F g 2 3 12→T g 1 2 12→False:=m3F g 1 2 3 12 l1_2 l2_3 l3_12
private lemma o31 (g:Ctx):T g 1 2 4→T g 1 4 5→F g 1 2 5→False:=m1T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o32 (g:Ctx):T g 1 2 4→T g 2 4 5→F g 1 2 5→False:=m3T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o33 (g:Ctx):T g 1 2 4→T g 2 4 6→F g 1 2 6→False:=m3T g 1 2 4 6 l1_2 l2_4 l4_6
private lemma o34 (g:Ctx):F g 1 2 4→F g 1 4 7→T g 1 2 7→False:=m1F g 1 2 4 7 l1_2 l2_4 l4_7
private lemma o35 (g:Ctx):F g 1 2 4→F g 2 4 7→T g 1 2 7→False:=m3F g 1 2 4 7 l1_2 l2_4 l4_7
private lemma o36 (g:Ctx):T g 1 2 4→T g 2 4 7→F g 1 2 7→False:=m3T g 1 2 4 7 l1_2 l2_4 l4_7
private lemma o37 (g:Ctx):F g 1 2 6→F g 2 5 6→T g 1 5 6→False:=m2F g 1 2 5 6 l1_2 l2_5 l5_6
private lemma o38 (g:Ctx):T g 1 2 6→T g 1 6 7→F g 1 2 7→False:=m1T g 1 2 6 7 l1_2 l2_6 l6_7
private lemma o39 (g:Ctx):T g 1 2 6→T g 2 6 7→F g 1 2 7→False:=m3T g 1 2 6 7 l1_2 l2_6 l6_7
private lemma o40 (g:Ctx):F g 1 2 6→F g 1 6 9→T g 1 2 9→False:=m1F g 1 2 6 9 l1_2 l2_6 l6_9
private lemma o41 (g:Ctx):F g 1 2 6→F g 2 6 9→T g 1 2 9→False:=m3F g 1 2 6 9 l1_2 l2_6 l6_9
private lemma o42 (g:Ctx):F g 1 3 4→F g 3 4 11→T g 1 3 11→False:=m3F g 1 3 4 11 l1_3 l3_4 l4_11
private lemma o43 (g:Ctx):F g 1 3 6→F g 3 6 12→T g 1 3 12→False:=m3F g 1 3 6 12 l1_3 l3_6 l6_12
private lemma o44 (g:Ctx):F g 1 3 7→F g 3 7 8→T g 1 3 8→False:=m3F g 1 3 7 8 l1_3 l3_7 l7_8
private lemma o45 (g:Ctx):F g 1 3 8→F g 1 8 11→T g 1 3 11→False:=m1F g 1 3 8 11 l1_3 l3_8 l8_11
private lemma o46 (g:Ctx):T g 1 3 9→T g 1 9 12→F g 1 3 12→False:=m1T g 1 3 9 12 l1_3 l3_9 l9_12
private lemma o47 (g:Ctx):T g 1 3 12→T g 3 9 12→F g 1 9 12→False:=m2T g 1 3 9 12 l1_3 l3_9 l9_12
private lemma o48 (g:Ctx):F g 1 3 11→F g 3 11 12→T g 1 3 12→False:=m3F g 1 3 11 12 l1_3 l3_11 l11_12
private lemma o49 (g:Ctx):F g 1 4 6→F g 4 6 11→T g 1 4 11→False:=m3F g 1 4 6 11 l1_4 l4_6 l6_11
private lemma o50 (g:Ctx):T g 1 5 6→T g 5 6 7→F g 1 5 7→False:=m3T g 1 5 6 7 l1_5 l5_6 l6_7
private lemma o51 (g:Ctx):F g 1 9 11→F g 9 11 12→T g 1 9 12→False:=m3F g 1 9 11 12 l1_9 l9_11 l11_12
private lemma o52 (g:Ctx):T g 2 3 4→T g 2 4 5→F g 2 3 5→False:=m1T g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o53 (g:Ctx):T g 2 3 5→T g 3 4 5→F g 2 4 5→False:=m2T g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o54 (g:Ctx):F g 2 3 4→F g 2 4 6→T g 2 3 6→False:=m1F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o55 (g:Ctx):T g 2 3 4→T g 2 4 6→F g 2 3 6→False:=m1T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o56 (g:Ctx):F g 2 3 6→F g 3 4 6→T g 2 4 6→False:=m2F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o57 (g:Ctx):F g 2 3 4→F g 3 4 6→T g 2 3 6→False:=m3F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o58 (g:Ctx):T g 2 3 4→T g 2 4 7→F g 2 3 7→False:=m1T g 2 3 4 7 l2_3 l3_4 l4_7
private lemma o59 (g:Ctx):F g 2 3 4→F g 2 4 9→T g 2 3 9→False:=m1F g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o60 (g:Ctx):T g 2 3 4→T g 2 4 9→F g 2 3 9→False:=m1T g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o61 (g:Ctx):F g 2 3 4→F g 3 4 9→T g 2 3 9→False:=m3F g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o62 (g:Ctx):T g 2 3 10→T g 3 4 10→F g 2 4 10→False:=m2T g 2 3 4 10 l2_3 l3_4 l4_10
private lemma o63 (g:Ctx):F g 2 3 4→F g 3 4 11→T g 2 3 11→False:=m3F g 2 3 4 11 l2_3 l3_4 l4_11
private lemma o64 (g:Ctx):F g 2 3 5→F g 2 5 6→T g 2 3 6→False:=m1F g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o65 (g:Ctx):T g 2 3 6→T g 3 5 6→F g 2 5 6→False:=m2T g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o66 (g:Ctx):F g 2 3 5→F g 2 5 9→T g 2 3 9→False:=m1F g 2 3 5 9 l2_3 l3_5 l5_9
private lemma o67 (g:Ctx):T g 2 3 5→T g 2 5 10→F g 2 3 10→False:=m1T g 2 3 5 10 l2_3 l3_5 l5_10
private lemma o68 (g:Ctx):T g 2 3 10→T g 3 5 10→F g 2 5 10→False:=m2T g 2 3 5 10 l2_3 l3_5 l5_10
private lemma o69 (g:Ctx):T g 2 3 5→T g 3 5 10→F g 2 3 10→False:=m3T g 2 3 5 10 l2_3 l3_5 l5_10
private lemma o70 (g:Ctx):T g 2 3 6→T g 2 6 7→F g 2 3 7→False:=m1T g 2 3 6 7 l2_3 l3_6 l6_7
private lemma o71 (g:Ctx):T g 2 3 6→T g 3 6 7→F g 2 3 7→False:=m3T g 2 3 6 7 l2_3 l3_6 l6_7
private lemma o72 (g:Ctx):F g 2 3 6→F g 2 6 9→T g 2 3 9→False:=m1F g 2 3 6 9 l2_3 l3_6 l6_9
private lemma o73 (g:Ctx):F g 2 3 6→F g 3 6 9→T g 2 3 9→False:=m3F g 2 3 6 9 l2_3 l3_6 l6_9
private lemma o74 (g:Ctx):T g 2 3 6→T g 2 6 12→F g 2 3 12→False:=m1T g 2 3 6 12 l2_3 l3_6 l6_12
private lemma o75 (g:Ctx):T g 2 3 6→T g 3 6 12→F g 2 3 12→False:=m3T g 2 3 6 12 l2_3 l3_6 l6_12
private lemma o76 (g:Ctx):F g 2 3 7→F g 2 7 9→T g 2 3 9→False:=m1F g 2 3 7 9 l2_3 l3_7 l7_9
private lemma o77 (g:Ctx):T g 2 3 10→T g 3 7 10→F g 2 7 10→False:=m2T g 2 3 7 10 l2_3 l3_7 l7_10
private lemma o78 (g:Ctx):F g 2 3 9→F g 3 9 12→T g 2 3 12→False:=m3F g 2 3 9 12 l2_3 l3_9 l9_12
private lemma o79 (g:Ctx):F g 2 4 5→F g 2 5 6→T g 2 4 6→False:=m1F g 2 4 5 6 l2_4 l4_5 l5_6
private lemma o80 (g:Ctx):F g 2 4 5→F g 2 5 7→T g 2 4 7→False:=m1F g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o81 (g:Ctx):T g 2 4 5→T g 2 5 8→F g 2 4 8→False:=m1T g 2 4 5 8 l2_4 l4_5 l5_8
private lemma o82 (g:Ctx):T g 2 4 5→T g 2 5 10→F g 2 4 10→False:=m1T g 2 4 5 10 l2_4 l4_5 l5_10
private lemma o83 (g:Ctx):T g 2 4 6→T g 2 6 7→F g 2 4 7→False:=m1T g 2 4 6 7 l2_4 l4_6 l6_7
private lemma o84 (g:Ctx):T g 2 4 6→T g 4 6 7→F g 2 4 7→False:=m3T g 2 4 6 7 l2_4 l4_6 l6_7
private lemma o85 (g:Ctx):F g 2 4 6→F g 4 6 8→T g 2 4 8→False:=m3F g 2 4 6 8 l2_4 l4_6 l6_8
private lemma o86 (g:Ctx):F g 2 4 6→F g 2 6 9→T g 2 4 9→False:=m1F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o87 (g:Ctx):F g 2 4 6→F g 4 6 9→T g 2 4 9→False:=m3F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o88 (g:Ctx):F g 2 4 6→F g 4 6 10→T g 2 4 10→False:=m3F g 2 4 6 10 l2_4 l4_6 l6_10
private lemma o89 (g:Ctx):F g 2 4 6→F g 4 6 11→T g 2 4 11→False:=m3F g 2 4 6 11 l2_4 l4_6 l6_11
private lemma o90 (g:Ctx):F g 2 4 7→F g 2 7 9→T g 2 4 9→False:=m1F g 2 4 7 9 l2_4 l4_7 l7_9
private lemma o91 (g:Ctx):T g 2 4 10→T g 4 7 10→F g 2 7 10→False:=m2T g 2 4 7 10 l2_4 l4_7 l7_10
private lemma o92 (g:Ctx):F g 2 4 11→F g 4 7 11→T g 2 7 11→False:=m2F g 2 4 7 11 l2_4 l4_7 l7_11
private lemma o93 (g:Ctx):F g 2 4 11→F g 4 9 11→T g 2 9 11→False:=m2F g 2 4 9 11 l2_4 l4_9 l9_11
private lemma o94 (g:Ctx):F g 2 5 6→F g 2 6 8→T g 2 5 8→False:=m1F g 2 5 6 8 l2_5 l5_6 l6_8
private lemma o95 (g:Ctx):F g 2 5 9→F g 5 6 9→T g 2 6 9→False:=m2F g 2 5 6 9 l2_5 l5_6 l6_9
private lemma o96 (g:Ctx):F g 2 5 6→F g 5 6 9→T g 2 5 9→False:=m3F g 2 5 6 9 l2_5 l5_6 l6_9
private lemma o97 (g:Ctx):T g 2 5 8→T g 5 7 8→F g 2 7 8→False:=m2T g 2 5 7 8 l2_5 l5_7 l7_8
private lemma o98 (g:Ctx):F g 2 5 9→F g 5 7 9→T g 2 7 9→False:=m2F g 2 5 7 9 l2_5 l5_7 l7_9
private lemma o99 (g:Ctx):F g 2 5 7→F g 2 7 10→T g 2 5 10→False:=m1F g 2 5 7 10 l2_5 l5_7 l7_10
private lemma o100 (g:Ctx):T g 2 5 8→T g 5 8 10→F g 2 5 10→False:=m3T g 2 5 8 10 l2_5 l5_8 l8_10
private lemma o101 (g:Ctx):F g 2 6 8→F g 6 7 8→T g 2 7 8→False:=m2F g 2 6 7 8 l2_6 l6_7 l7_8
private lemma o102 (g:Ctx):F g 2 6 7→F g 6 7 8→T g 2 6 8→False:=m3F g 2 6 7 8 l2_6 l6_7 l7_8
private lemma o103 (g:Ctx):T g 2 6 10→T g 6 7 10→F g 2 7 10→False:=m2T g 2 6 7 10 l2_6 l6_7 l7_10
private lemma o104 (g:Ctx):T g 2 6 7→T g 6 7 10→F g 2 6 10→False:=m3T g 2 6 7 10 l2_6 l6_7 l7_10
private lemma o105 (g:Ctx):F g 2 6 9→F g 6 9 12→T g 2 6 12→False:=m3F g 2 6 9 12 l2_6 l6_9 l9_12
private lemma o106 (g:Ctx):T g 2 7 8→T g 7 8 10→F g 2 7 10→False:=m3T g 2 7 8 10 l2_7 l7_8 l8_10
private lemma o107 (g:Ctx):F g 2 9 11→F g 9 11 12→T g 2 9 12→False:=m3F g 2 9 11 12 l2_9 l9_11 l11_12
private lemma o108 (g:Ctx):F g 3 4 5→F g 3 5 7→T g 3 4 7→False:=m1F g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o109 (g:Ctx):T g 3 4 8→T g 4 5 8→F g 3 5 8→False:=m2T g 3 4 5 8 l3_4 l4_5 l5_8
private lemma o110 (g:Ctx):T g 3 4 6→T g 3 6 7→F g 3 4 7→False:=m1T g 3 4 6 7 l3_4 l4_6 l6_7
private lemma o111 (g:Ctx):T g 3 4 6→T g 4 6 7→F g 3 4 7→False:=m3T g 3 4 6 7 l3_4 l4_6 l6_7
private lemma o112 (g:Ctx):F g 3 4 9→F g 4 6 9→T g 3 6 9→False:=m2F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o113 (g:Ctx):F g 3 4 6→F g 3 6 11→T g 3 4 11→False:=m1F g 3 4 6 11 l3_4 l4_6 l6_11
private lemma o114 (g:Ctx):F g 3 4 12→F g 4 6 12→T g 3 6 12→False:=m2F g 3 4 6 12 l3_4 l4_6 l6_12
private lemma o115 (g:Ctx):F g 3 4 6→F g 4 6 12→T g 3 4 12→False:=m3F g 3 4 6 12 l3_4 l4_6 l6_12
private lemma o116 (g:Ctx):T g 3 4 10→T g 4 7 10→F g 3 7 10→False:=m2T g 3 4 7 10 l3_4 l4_7 l7_10
private lemma o117 (g:Ctx):T g 3 4 7→T g 4 7 10→F g 3 4 10→False:=m3T g 3 4 7 10 l3_4 l4_7 l7_10
private lemma o118 (g:Ctx):F g 3 4 8→F g 4 8 11→T g 3 4 11→False:=m3F g 3 4 8 11 l3_4 l4_8 l8_11
private lemma o119 (g:Ctx):F g 3 4 11→F g 4 9 11→T g 3 9 11→False:=m2F g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o120 (g:Ctx):T g 3 4 11→T g 4 9 11→F g 3 9 11→False:=m2T g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o121 (g:Ctx):F g 3 4 9→F g 4 9 11→T g 3 4 11→False:=m3F g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o122 (g:Ctx):T g 3 5 6→T g 3 6 7→F g 3 5 7→False:=m1T g 3 5 6 7 l3_5 l5_6 l6_7
private lemma o123 (g:Ctx):T g 3 5 6→T g 5 6 7→F g 3 5 7→False:=m3T g 3 5 6 7 l3_5 l5_6 l6_7
private lemma o124 (g:Ctx):F g 3 5 9→F g 5 6 9→T g 3 6 9→False:=m2F g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o125 (g:Ctx):F g 3 5 6→F g 5 6 9→T g 3 5 9→False:=m3F g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o126 (g:Ctx):F g 3 5 9→F g 5 7 9→T g 3 7 9→False:=m2F g 3 5 7 9 l3_5 l5_7 l7_9
private lemma o127 (g:Ctx):F g 3 5 7→F g 5 7 9→T g 3 5 9→False:=m3F g 3 5 7 9 l3_5 l5_7 l7_9
private lemma o128 (g:Ctx):F g 3 5 7→F g 3 7 12→T g 3 5 12→False:=m1F g 3 5 7 12 l3_5 l5_7 l7_12
private lemma o129 (g:Ctx):F g 3 5 11→F g 5 8 11→T g 3 8 11→False:=m2F g 3 5 8 11 l3_5 l5_8 l8_11
private lemma o130 (g:Ctx):F g 3 5 11→F g 5 10 11→T g 3 10 11→False:=m2F g 3 5 10 11 l3_5 l5_10 l10_11
private lemma o131 (g:Ctx):T g 3 6 7→T g 6 7 10→F g 3 6 10→False:=m3T g 3 6 7 10 l3_6 l6_7 l7_10
private lemma o132 (g:Ctx):T g 3 6 10→T g 6 8 10→F g 3 8 10→False:=m2T g 3 6 8 10 l3_6 l6_8 l8_10
private lemma o133 (g:Ctx):T g 3 6 11→T g 6 9 11→F g 3 9 11→False:=m2T g 3 6 9 11 l3_6 l6_9 l9_11
private lemma o134 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 6 11→False:=m3T g 3 6 9 11 l3_6 l6_9 l9_11
private lemma o135 (g:Ctx):F g 3 6 9→F g 6 9 12→T g 3 6 12→False:=m3F g 3 6 9 12 l3_6 l6_9 l9_12
private lemma o136 (g:Ctx):F g 3 6 11→F g 3 11 12→T g 3 6 12→False:=m1F g 3 6 11 12 l3_6 l6_11 l11_12
private lemma o137 (g:Ctx):F g 3 6 13→F g 6 11 13→T g 3 11 13→False:=m2F g 3 6 11 13 l3_6 l6_11 l11_13
private lemma o138 (g:Ctx):F g 3 6 11→F g 6 11 13→T g 3 6 13→False:=m3F g 3 6 11 13 l3_6 l6_11 l11_13
private lemma o139 (g:Ctx):F g 3 7 8→F g 7 8 11→T g 3 7 11→False:=m3F g 3 7 8 11 l3_7 l7_8 l8_11
private lemma o140 (g:Ctx):F g 3 7 11→F g 7 10 11→T g 3 10 11→False:=m2F g 3 7 10 11 l3_7 l7_10 l10_11
private lemma o141 (g:Ctx):F g 3 9 12→F g 9 11 12→T g 3 11 12→False:=m2F g 3 9 11 12 l3_9 l9_11 l11_12
private lemma o142 (g:Ctx):F g 3 9 11→F g 9 11 12→T g 3 9 12→False:=m3F g 3 9 11 12 l3_9 l9_11 l11_12
private lemma o143 (g:Ctx):F g 3 9 11→F g 3 11 13→T g 3 9 13→False:=m1F g 3 9 11 13 l3_9 l9_11 l11_13
private lemma o144 (g:Ctx):F g 3 9 13→F g 9 11 13→T g 3 11 13→False:=m2F g 3 9 11 13 l3_9 l9_11 l11_13
private lemma o145 (g:Ctx):F g 3 9 11→F g 9 11 13→T g 3 9 13→False:=m3F g 3 9 11 13 l3_9 l9_11 l11_13
private lemma o146 (g:Ctx):F g 3 9 13→F g 9 12 13→T g 3 12 13→False:=m2F g 3 9 12 13 l3_9 l9_12 l12_13
private lemma o147 (g:Ctx):F g 3 9 12→F g 9 12 13→T g 3 9 13→False:=m3F g 3 9 12 13 l3_9 l9_12 l12_13
private lemma o148 (g:Ctx):T g 3 11 13→T g 11 12 13→F g 3 12 13→False:=m2T g 3 11 12 13 l3_11 l11_12 l12_13
private lemma o149 (g:Ctx):T g 3 11 12→T g 11 12 13→F g 3 11 13→False:=m3T g 3 11 12 13 l3_11 l11_12 l12_13
private lemma o150 (g:Ctx):T g 4 5 6→T g 4 6 7→F g 4 5 7→False:=m1T g 4 5 6 7 l4_5 l5_6 l6_7
private lemma o151 (g:Ctx):T g 4 5 6→T g 5 6 7→F g 4 5 7→False:=m3T g 4 5 6 7 l4_5 l5_6 l6_7
private lemma o152 (g:Ctx):F g 4 5 9→F g 5 6 9→T g 4 6 9→False:=m2F g 4 5 6 9 l4_5 l5_6 l6_9
private lemma o153 (g:Ctx):F g 4 5 6→F g 5 6 9→T g 4 5 9→False:=m3F g 4 5 6 9 l4_5 l5_6 l6_9
private lemma o154 (g:Ctx):F g 4 5 11→F g 5 6 11→T g 4 6 11→False:=m2F g 4 5 6 11 l4_5 l5_6 l6_11
private lemma o155 (g:Ctx):T g 4 5 7→T g 5 7 8→F g 4 5 8→False:=m3T g 4 5 7 8 l4_5 l5_7 l7_8
private lemma o156 (g:Ctx):F g 4 5 9→F g 5 7 9→T g 4 7 9→False:=m2F g 4 5 7 9 l4_5 l5_7 l7_9
private lemma o157 (g:Ctx):F g 4 5 7→F g 5 7 9→T g 4 5 9→False:=m3F g 4 5 7 9 l4_5 l5_7 l7_9
private lemma o158 (g:Ctx):F g 4 5 7→F g 4 7 11→T g 4 5 11→False:=m1F g 4 5 7 11 l4_5 l5_7 l7_11
private lemma o159 (g:Ctx):F g 4 5 7→F g 4 7 12→T g 4 5 12→False:=m1F g 4 5 7 12 l4_5 l5_7 l7_12
private lemma o160 (g:Ctx):F g 4 5 9→F g 5 8 9→T g 4 8 9→False:=m2F g 4 5 8 9 l4_5 l5_8 l8_9
private lemma o161 (g:Ctx):F g 4 5 11→F g 5 8 11→T g 4 8 11→False:=m2F g 4 5 8 11 l4_5 l5_8 l8_11
private lemma o162 (g:Ctx):F g 4 5 11→F g 5 10 11→T g 4 10 11→False:=m2F g 4 5 10 11 l4_5 l5_10 l10_11
private lemma o163 (g:Ctx):T g 4 6 10→T g 6 7 10→F g 4 7 10→False:=m2T g 4 6 7 10 l4_6 l6_7 l7_10
private lemma o164 (g:Ctx):T g 4 6 7→T g 6 7 10→F g 4 6 10→False:=m3T g 4 6 7 10 l4_6 l6_7 l7_10
private lemma o165 (g:Ctx):T g 4 6 7→T g 4 7 12→F g 4 6 12→False:=m1T g 4 6 7 12 l4_6 l6_7 l7_12
private lemma o166 (g:Ctx):T g 4 6 10→T g 6 8 10→F g 4 8 10→False:=m2T g 4 6 8 10 l4_6 l6_8 l8_10
private lemma o167 (g:Ctx):F g 4 6 8→F g 4 8 11→T g 4 6 11→False:=m1F g 4 6 8 11 l4_6 l6_8 l8_11
private lemma o168 (g:Ctx):T g 4 6 11→T g 6 9 11→F g 4 9 11→False:=m2T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o169 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 6 11→False:=m3T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o170 (g:Ctx):F g 4 6 9→F g 6 9 12→T g 4 6 12→False:=m3F g 4 6 9 12 l4_6 l6_9 l9_12
private lemma o171 (g:Ctx):T g 4 6 11→T g 4 11 12→F g 4 6 12→False:=m1T g 4 6 11 12 l4_6 l6_11 l11_12
private lemma o172 (g:Ctx):T g 4 7 10→T g 7 8 10→F g 4 8 10→False:=m2T g 4 7 8 10 l4_7 l7_8 l8_10
private lemma o173 (g:Ctx):F g 4 7 11→F g 7 10 11→T g 4 10 11→False:=m2F g 4 7 10 11 l4_7 l7_10 l10_11
private lemma o174 (g:Ctx):T g 4 7 13→T g 7 10 13→F g 4 10 13→False:=m2T g 4 7 10 13 l4_7 l7_10 l10_13
private lemma o175 (g:Ctx):T g 4 7 10→T g 7 10 13→F g 4 7 13→False:=m3T g 4 7 10 13 l4_7 l7_10 l10_13
private lemma o176 (g:Ctx):T g 4 8 11→T g 8 9 11→F g 4 9 11→False:=m2T g 4 8 9 11 l4_8 l8_9 l9_11
private lemma o177 (g:Ctx):T g 4 8 9→T g 8 9 11→F g 4 8 11→False:=m3T g 4 8 9 11 l4_8 l8_9 l9_11
private lemma o178 (g:Ctx):F g 4 8 15→F g 8 9 15→T g 4 9 15→False:=m2F g 4 8 9 15 l4_8 l8_9 l9_15
private lemma o179 (g:Ctx):F g 4 8 11→F g 8 10 11→T g 4 10 11→False:=m2F g 4 8 10 11 l4_8 l8_10 l10_11
private lemma o180 (g:Ctx):T g 4 8 12→T g 8 11 12→F g 4 11 12→False:=m2T g 4 8 11 12 l4_8 l8_11 l11_12
private lemma o181 (g:Ctx):F g 4 8 11→F g 4 11 15→T g 4 8 15→False:=m1F g 4 8 11 15 l4_8 l8_11 l11_15
private lemma o182 (g:Ctx):F g 4 9 11→F g 9 11 12→T g 4 9 12→False:=m3F g 4 9 11 12 l4_9 l9_11 l11_12
private lemma o183 (g:Ctx):F g 4 9 11→F g 9 11 13→T g 4 9 13→False:=m3F g 4 9 11 13 l4_9 l9_11 l11_13
private lemma o184 (g:Ctx):F g 4 9 13→F g 9 12 13→T g 4 12 13→False:=m2F g 4 9 12 13 l4_9 l9_12 l12_13
private lemma o185 (g:Ctx):F g 4 9 15→F g 9 14 15→T g 4 14 15→False:=m2F g 4 9 14 15 l4_9 l9_14 l14_15
private lemma o186 (g:Ctx):F g 4 9 14→F g 9 14 15→T g 4 9 15→False:=m3F g 4 9 14 15 l4_9 l9_14 l14_15
private lemma o187 (g:Ctx):T g 4 10 12→T g 10 12 13→F g 4 10 13→False:=m3T g 4 10 12 13 l4_10 l10_12 l12_13
private lemma o188 (g:Ctx):F g 4 11 12→F g 11 12 15→T g 4 11 15→False:=m3F g 4 11 12 15 l4_11 l11_12 l12_15
private lemma o189 (g:Ctx):T g 5 6 7→T g 5 7 8→F g 5 6 8→False:=m1T g 5 6 7 8 l5_6 l6_7 l7_8
private lemma o190 (g:Ctx):T g 5 6 7→T g 5 7 9→F g 5 6 9→False:=m1T g 5 6 7 9 l5_6 l6_7 l7_9
private lemma o191 (g:Ctx):T g 5 6 7→T g 6 7 10→F g 5 6 10→False:=m3T g 5 6 7 10 l5_6 l6_7 l7_10
private lemma o192 (g:Ctx):T g 5 6 10→T g 6 8 10→F g 5 8 10→False:=m2T g 5 6 8 10 l5_6 l6_8 l8_10
private lemma o193 (g:Ctx):T g 5 6 8→T g 5 8 11→F g 5 6 11→False:=m1T g 5 6 8 11 l5_6 l6_8 l8_11
private lemma o194 (g:Ctx):T g 5 6 8→T g 5 8 12→F g 5 6 12→False:=m1T g 5 6 8 12 l5_6 l6_8 l8_12
private lemma o195 (g:Ctx):F g 5 6 9→F g 6 9 12→T g 5 6 12→False:=m3F g 5 6 9 12 l5_6 l6_9 l9_12
private lemma o196 (g:Ctx):T g 5 6 11→T g 5 11 13→F g 5 6 13→False:=m1T g 5 6 11 13 l5_6 l6_11 l11_13
private lemma o197 (g:Ctx):T g 5 7 8→T g 5 8 9→F g 5 7 9→False:=m1T g 5 7 8 9 l5_7 l7_8 l8_9
private lemma o198 (g:Ctx):T g 5 7 10→T g 7 8 10→F g 5 8 10→False:=m2T g 5 7 8 10 l5_7 l7_8 l8_10
private lemma o199 (g:Ctx):T g 5 7 8→T g 7 8 10→F g 5 7 10→False:=m3T g 5 7 8 10 l5_7 l7_8 l8_10
private lemma o200 (g:Ctx):T g 5 7 8→T g 5 8 11→F g 5 7 11→False:=m1T g 5 7 8 11 l5_7 l7_8 l8_11
private lemma o201 (g:Ctx):T g 5 7 8→T g 7 8 12→F g 5 7 12→False:=m3T g 5 7 8 12 l5_7 l7_8 l8_12
private lemma o202 (g:Ctx):T g 5 7 8→T g 5 8 13→F g 5 7 13→False:=m1T g 5 7 8 13 l5_7 l7_8 l8_13
private lemma o203 (g:Ctx):T g 5 7 8→T g 7 8 13→F g 5 7 13→False:=m3T g 5 7 8 13 l5_7 l7_8 l8_13
private lemma o204 (g:Ctx):T g 5 8 9→T g 8 9 11→F g 5 8 11→False:=m3T g 5 8 9 11 l5_8 l8_9 l9_11
private lemma o205 (g:Ctx):F g 5 8 11→F g 8 10 11→T g 5 10 11→False:=m2F g 5 8 10 11 l5_8 l8_10 l10_11
private lemma o206 (g:Ctx):F g 5 8 10→F g 8 10 11→T g 5 8 11→False:=m3F g 5 8 10 11 l5_8 l8_10 l10_11
private lemma o207 (g:Ctx):F g 5 8 12→F g 8 10 12→T g 5 10 12→False:=m2F g 5 8 10 12 l5_8 l8_10 l10_12
private lemma o208 (g:Ctx):F g 5 8 11→F g 8 11 12→T g 5 8 12→False:=m3F g 5 8 11 12 l5_8 l8_11 l11_12
private lemma o209 (g:Ctx):T g 5 8 11→T g 8 11 12→F g 5 8 12→False:=m3T g 5 8 11 12 l5_8 l8_11 l11_12
private lemma o210 (g:Ctx):T g 5 8 11→T g 8 11 13→F g 5 8 13→False:=m3T g 5 8 11 13 l5_8 l8_11 l11_13
private lemma o211 (g:Ctx):T g 5 8 12→T g 5 12 13→F g 5 8 13→False:=m1T g 5 8 12 13 l5_8 l8_12 l12_13
private lemma o212 (g:Ctx):T g 5 10 12→T g 5 12 13→F g 5 10 13→False:=m1T g 5 10 12 13 l5_10 l10_12 l12_13
private lemma o213 (g:Ctx):T g 5 10 12→T g 10 12 13→F g 5 10 13→False:=m3T g 5 10 12 13 l5_10 l10_12 l12_13
private lemma o214 (g:Ctx):F g 6 7 9→F g 7 8 9→T g 6 8 9→False:=m2F g 6 7 8 9 l6_7 l7_8 l8_9
private lemma o215 (g:Ctx):F g 6 7 8→F g 7 8 9→T g 6 7 9→False:=m3F g 6 7 8 9 l6_7 l7_8 l8_9
private lemma o216 (g:Ctx):F g 6 7 8→F g 6 8 10→T g 6 7 10→False:=m1F g 6 7 8 10 l6_7 l7_8 l8_10
private lemma o217 (g:Ctx):F g 6 7 11→F g 7 8 11→T g 6 8 11→False:=m2F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o218 (g:Ctx):F g 6 7 8→F g 7 8 11→T g 6 7 11→False:=m3F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o219 (g:Ctx):F g 6 7 11→F g 7 10 11→T g 6 10 11→False:=m2F g 6 7 10 11 l6_7 l7_10 l10_11
private lemma o220 (g:Ctx):F g 6 8 10→F g 8 10 12→T g 6 8 12→False:=m3F g 6 8 10 12 l6_8 l8_10 l10_12
private lemma o221 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 9 12→False:=m3T g 6 9 11 12 l6_9 l9_11 l11_12
private lemma o222 (g:Ctx):T g 6 9 13→T g 9 11 13→F g 6 11 13→False:=m2T g 6 9 11 13 l6_9 l9_11 l11_13
private lemma o223 (g:Ctx):T g 6 11 13→T g 11 12 13→F g 6 12 13→False:=m2T g 6 11 12 13 l6_11 l11_12 l12_13
private lemma o224 (g:Ctx):F g 6 11 14→F g 11 12 14→T g 6 12 14→False:=m2F g 6 11 12 14 l6_11 l11_12 l12_14
private lemma o225 (g:Ctx):F g 6 11 15→F g 11 12 15→T g 6 12 15→False:=m2F g 6 11 12 15 l6_11 l11_12 l12_15
private lemma o226 (g:Ctx):F g 6 11 13→F g 11 13 14→T g 6 11 14→False:=m3F g 6 11 13 14 l6_11 l11_13 l13_14
private lemma o227 (g:Ctx):T g 7 8 10→T g 7 10 11→F g 7 8 11→False:=m1T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o228 (g:Ctx):T g 7 8 10→T g 8 10 11→F g 7 8 11→False:=m3T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o229 (g:Ctx):T g 7 8 10→T g 8 10 13→F g 7 8 13→False:=m3T g 7 8 10 13 l7_8 l8_10 l10_13
private lemma o230 (g:Ctx):F g 7 8 11→F g 7 11 12→T g 7 8 12→False:=m1F g 7 8 11 12 l7_8 l8_11 l11_12
private lemma o231 (g:Ctx):F g 7 8 11→F g 8 11 13→T g 7 8 13→False:=m3F g 7 8 11 13 l7_8 l8_11 l11_13
private lemma o232 (g:Ctx):T g 8 9 13→T g 9 10 13→F g 8 10 13→False:=m2T g 8 9 10 13 l8_9 l9_10 l10_13
private lemma o233 (g:Ctx):T g 8 9 11→T g 8 11 12→F g 8 9 12→False:=m1T g 8 9 11 12 l8_9 l9_11 l11_12
private lemma o234 (g:Ctx):F g 8 9 12→F g 9 11 12→T g 8 11 12→False:=m2F g 8 9 11 12 l8_9 l9_11 l11_12
private lemma o235 (g:Ctx):T g 8 9 11→T g 8 11 13→F g 8 9 13→False:=m1T g 8 9 11 13 l8_9 l9_11 l11_13
private lemma o236 (g:Ctx):T g 8 9 11→T g 9 11 13→F g 8 9 13→False:=m3T g 8 9 11 13 l8_9 l9_11 l11_13
private lemma o237 (g:Ctx):T g 8 9 13→T g 9 12 13→F g 8 12 13→False:=m2T g 8 9 12 13 l8_9 l9_12 l12_13
private lemma o238 (g:Ctx):F g 8 10 13→F g 10 12 13→T g 8 12 13→False:=m2F g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o239 (g:Ctx):T g 8 11 12→T g 8 12 13→F g 8 11 13→False:=m1T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o240 (g:Ctx):T g 8 11 13→T g 11 12 13→F g 8 12 13→False:=m2T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o241 (g:Ctx):T g 8 11 12→T g 11 12 13→F g 8 11 13→False:=m3T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o242 (g:Ctx):T g 8 11 12→T g 8 12 14→F g 8 11 14→False:=m1T g 8 11 12 14 l8_11 l11_12 l12_14
private lemma o243 (g:Ctx):T g 8 11 14→T g 11 13 14→F g 8 13 14→False:=m2T g 8 11 13 14 l8_11 l11_13 l13_14
private lemma o244 (g:Ctx):T g 8 11 15→T g 11 13 15→F g 8 13 15→False:=m2T g 8 11 13 15 l8_11 l11_13 l13_15
private lemma o245 (g:Ctx):F g 8 12 14→F g 12 13 14→T g 8 13 14→False:=m2F g 8 12 13 14 l8_12 l12_13 l13_14
private lemma o246 (g:Ctx):F g 9 11 12→F g 9 12 13→T g 9 11 13→False:=m1F g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o247 (g:Ctx):F g 9 11 12→F g 11 12 13→T g 9 11 13→False:=m3F g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o248 (g:Ctx):F g 9 11 14→F g 11 12 14→T g 9 12 14→False:=m2F g 9 11 12 14 l9_11 l11_12 l12_14
private lemma o249 (g:Ctx):F g 9 11 12→F g 11 12 15→T g 9 11 15→False:=m3F g 9 11 12 15 l9_11 l11_12 l12_15
private lemma o250 (g:Ctx):F g 9 11 14→F g 11 13 14→T g 9 13 14→False:=m2F g 9 11 13 14 l9_11 l11_13 l13_14
private lemma o251 (g:Ctx):F g 9 11 13→F g 11 13 14→T g 9 11 14→False:=m3F g 9 11 13 14 l9_11 l11_13 l13_14
private lemma o252 (g:Ctx):F g 9 11 15→F g 11 14 15→T g 9 14 15→False:=m2F g 9 11 14 15 l9_11 l11_14 l14_15
private lemma o253 (g:Ctx):F g 9 12 14→F g 12 13 14→T g 9 13 14→False:=m2F g 9 12 13 14 l9_12 l12_13 l13_14
private lemma o254 (g:Ctx):F g 9 12 13→F g 12 13 14→T g 9 12 14→False:=m3F g 9 12 13 14 l9_12 l12_13 l13_14
private lemma o255 (g:Ctx):F g 9 12 13→F g 12 13 15→T g 9 12 15→False:=m3F g 9 12 13 15 l9_12 l12_13 l13_15
private lemma o256 (g:Ctx):F g 9 12 15→F g 12 14 15→T g 9 14 15→False:=m2F g 9 12 14 15 l9_12 l12_14 l14_15
private lemma o257 (g:Ctx):F g 10 12 14→F g 12 13 14→T g 10 13 14→False:=m2F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o258 (g:Ctx):F g 10 12 13→F g 12 13 14→T g 10 12 14→False:=m3F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o259 (g:Ctx):F g 11 12 13→F g 11 13 14→T g 11 12 14→False:=m1F g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o260 (g:Ctx):T g 11 12 13→T g 11 13 14→F g 11 12 14→False:=m1T g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o261 (g:Ctx):F g 11 12 14→F g 12 13 14→T g 11 13 14→False:=m2F g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o262 (g:Ctx):F g 11 12 13→F g 12 13 14→T g 11 12 14→False:=m3F g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o263 (g:Ctx):F g 11 12 15→F g 12 13 15→T g 11 13 15→False:=m2F g 11 12 13 15 l11_12 l12_13 l13_15
private lemma o264 (g:Ctx):F g 11 13 15→F g 13 14 15→T g 11 14 15→False:=m2F g 11 13 14 15 l11_13 l13_14 l14_15
private lemma o265 (g:Ctx):F g 12 13 14→F g 12 14 15→T g 12 13 15→False:=m1F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o266 (g:Ctx):F g 12 13 15→F g 13 14 15→T g 12 14 15→False:=m2F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o267 (g:Ctx):F g 12 13 14→F g 13 14 15→T g 12 13 15→False:=m3F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o268 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 5→False:=k5 g 0 1 2 4 5 l0_1 l1_2 l2_4 l4_5
private lemma o269 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 10→False:=k5 g 0 1 2 4 10 l0_1 l1_2 l2_4 l4_10
private lemma o270 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 8→False:=k5 g 0 1 2 5 8 l0_1 l1_2 l2_5 l5_8
private lemma o271 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 10→False:=k5 g 0 1 2 5 10 l0_1 l1_2 l2_5 l5_10
private lemma o272 (g:Ctx):T g 0 1 2→T g 1 2 6→T g 2 6 7→False:=k5 g 0 1 2 6 7 l0_1 l1_2 l2_6 l6_7
private lemma o273 (g:Ctx):T g 0 1 2→T g 1 2 7→T g 2 7 10→False:=k5 g 0 1 2 7 10 l0_1 l1_2 l2_7 l7_10
private lemma o274 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 5→False:=k5 g 0 1 3 4 5 l0_1 l1_3 l3_4 l4_5
private lemma o275 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 6→False:=k5 g 0 1 3 4 6 l0_1 l1_3 l3_4 l4_6
private lemma o276 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 7→False:=k5 g 0 1 3 4 7 l0_1 l1_3 l3_4 l4_7
private lemma o277 (g:Ctx):T g 0 1 3→T g 1 3 6→T g 3 6 7→False:=k5 g 0 1 3 6 7 l0_1 l1_3 l3_6 l6_7
private lemma o278 (g:Ctx):T g 0 1 4→T g 1 4 7→T g 4 7 10→False:=k5 g 0 1 4 7 10 l0_1 l1_4 l4_7 l7_10
private lemma o279 (g:Ctx):T g 0 1 5→T g 1 5 8→T g 5 8 10→False:=k5 g 0 1 5 8 10 l0_1 l1_5 l5_8 l8_10
private lemma o280 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 5→False:=k5 g 0 2 3 4 5 l0_2 l2_3 l3_4 l4_5
private lemma o281 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 10→False:=k5 g 0 2 3 4 10 l0_2 l2_3 l3_4 l4_10
private lemma o282 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 10→False:=k5 g 0 2 3 5 10 l0_2 l2_3 l3_5 l5_10
private lemma o283 (g:Ctx):T g 0 2 3→T g 2 3 6→T g 3 6 7→False:=k5 g 0 2 3 6 7 l0_2 l2_3 l3_6 l6_7
private lemma o284 (g:Ctx):T g 0 2 3→T g 2 3 8→T g 3 8 10→False:=k5 g 0 2 3 8 10 l0_2 l2_3 l3_8 l8_10
private lemma o285 (g:Ctx):T g 0 2 4→T g 2 4 5→T g 4 5 10→False:=k5 g 0 2 4 5 10 l0_2 l2_4 l4_5 l5_10
private lemma o286 (g:Ctx):T g 0 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 0 2 4 6 7 l0_2 l2_4 l4_6 l6_7
private lemma o287 (g:Ctx):T g 0 2 4→T g 2 4 8→T g 4 8 10→False:=k5 g 0 2 4 8 10 l0_2 l2_4 l4_8 l8_10
private lemma o288 (g:Ctx):T g 0 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 0 2 5 8 10 l0_2 l2_5 l5_8 l8_10
private lemma o289 (g:Ctx):T g 0 2 6→T g 2 6 7→T g 6 7 10→False:=k5 g 0 2 6 7 10 l0_2 l2_6 l6_7 l7_10
private lemma o290 (g:Ctx):T g 0 2 7→T g 2 7 8→T g 7 8 10→False:=k5 g 0 2 7 8 10 l0_2 l2_7 l7_8 l8_10
private lemma o291 (g:Ctx):T g 0 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 0 3 4 6 7 l0_3 l3_4 l4_6 l6_7
private lemma o292 (g:Ctx):T g 0 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 0 3 4 7 10 l0_3 l3_4 l4_7 l7_10
private lemma o293 (g:Ctx):T g 0 3 4→T g 3 4 10→T g 4 10 13→False:=k5 g 0 3 4 10 13 l0_3 l3_4 l4_10 l10_13
private lemma o294 (g:Ctx):T g 0 3 5→T g 3 5 10→T g 5 10 13→False:=k5 g 0 3 5 10 13 l0_3 l3_5 l5_10 l10_13
private lemma o295 (g:Ctx):T g 0 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 0 3 6 7 10 l0_3 l3_6 l6_7 l7_10
private lemma o296 (g:Ctx):T g 0 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 0 3 7 10 13 l0_3 l3_7 l7_10 l10_13
private lemma o297 (g:Ctx):T g 0 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 0 4 5 8 10 l0_4 l4_5 l5_8 l8_10
private lemma o298 (g:Ctx):T g 0 4 5→T g 4 5 12→T g 5 12 13→False:=k5 g 0 4 5 12 13 l0_4 l4_5 l5_12 l12_13
private lemma o299 (g:Ctx):T g 0 4 9→T g 4 9 11→T g 9 11 12→False:=k5 g 0 4 9 11 12 l0_4 l4_9 l9_11 l11_12
private lemma o300 (g:Ctx):T g 0 4 9→T g 4 9 11→T g 9 11 13→False:=k5 g 0 4 9 11 13 l0_4 l4_9 l9_11 l11_13
private lemma o301 (g:Ctx):T g 0 5 6→T g 5 6 7→T g 6 7 10→False:=k5 g 0 5 6 7 10 l0_5 l5_6 l6_7 l7_10
private lemma o302 (g:Ctx):T g 0 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 0 5 7 8 10 l0_5 l5_7 l7_8 l8_10
private lemma o303 (g:Ctx):T g 1 2 4→T g 2 4 5→T g 4 5 9→False:=k5 g 1 2 4 5 9 l1_2 l2_4 l4_5 l5_9
private lemma o304 (g:Ctx):T g 1 2 4→T g 2 4 5→T g 4 5 10→False:=k5 g 1 2 4 5 10 l1_2 l2_4 l4_5 l5_10
private lemma o305 (g:Ctx):T g 1 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 1 2 4 6 7 l1_2 l2_4 l4_6 l6_7
private lemma o306 (g:Ctx):T g 1 2 4→T g 2 4 7→T g 4 7 10→False:=k5 g 1 2 4 7 10 l1_2 l2_4 l4_7 l7_10
private lemma o307 (g:Ctx):T g 1 2 4→T g 2 4 8→T g 4 8 10→False:=k5 g 1 2 4 8 10 l1_2 l2_4 l4_8 l8_10
private lemma o308 (g:Ctx):T g 1 2 4→T g 2 4 11→T g 4 11 13→False:=k5 g 1 2 4 11 13 l1_2 l2_4 l4_11 l11_13
private lemma o309 (g:Ctx):T g 1 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 1 2 5 8 10 l1_2 l2_5 l5_8 l8_10
private lemma o310 (g:Ctx):T g 1 2 6→T g 2 6 7→T g 6 7 10→False:=k5 g 1 2 6 7 10 l1_2 l2_6 l6_7 l7_10
private lemma o311 (g:Ctx):T g 1 2 6→T g 2 6 8→T g 6 8 10→False:=k5 g 1 2 6 8 10 l1_2 l2_6 l6_8 l8_10
private lemma o312 (g:Ctx):T g 1 2 7→T g 2 7 8→T g 7 8 10→False:=k5 g 1 2 7 8 10 l1_2 l2_7 l7_8 l8_10
private lemma o313 (g:Ctx):T g 1 2 7→T g 2 7 10→T g 7 10 13→False:=k5 g 1 2 7 10 13 l1_2 l2_7 l7_10 l10_13
private lemma o314 (g:Ctx):T g 1 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 1 3 4 6 7 l1_3 l3_4 l4_6 l6_7
private lemma o315 (g:Ctx):T g 1 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 1 3 5 8 10 l1_3 l3_5 l5_8 l8_10
private lemma o316 (g:Ctx):T g 1 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 1 3 6 7 10 l1_3 l3_6 l6_7 l7_10
private lemma o317 (g:Ctx):T g 1 3 6→T g 3 6 8→T g 6 8 10→False:=k5 g 1 3 6 8 10 l1_3 l3_6 l6_8 l8_10
private lemma o318 (g:Ctx):T g 1 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 1 3 7 8 10 l1_3 l3_7 l7_8 l8_10
private lemma o319 (g:Ctx):T g 1 3 7→T g 3 7 12→T g 7 12 13→False:=k5 g 1 3 7 12 13 l1_3 l3_7 l7_12 l12_13
private lemma o320 (g:Ctx):T g 1 4 5→T g 4 5 7→T g 5 7 8→False:=k5 g 1 4 5 7 8 l1_4 l4_5 l5_7 l7_8
private lemma o321 (g:Ctx):T g 1 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 1 4 6 8 10 l1_4 l4_6 l6_8 l8_10
private lemma o322 (g:Ctx):T g 1 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 1 4 7 8 10 l1_4 l4_7 l7_8 l8_10
private lemma o323 (g:Ctx):T g 1 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 1 5 7 8 10 l1_5 l5_7 l7_8 l8_10
private lemma o324 (g:Ctx):T g 1 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 1 6 9 11 13 l1_6 l6_9 l9_11 l11_13
private lemma o325 (g:Ctx):T g 1 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 1 8 11 12 13 l1_8 l8_11 l11_12 l12_13
private lemma o326 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 9→False:=k5 g 2 3 4 5 9 l2_3 l3_4 l4_5 l5_9
private lemma o327 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 10→False:=k5 g 2 3 4 5 10 l2_3 l3_4 l4_5 l5_10
private lemma o328 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 2 3 4 6 7 l2_3 l3_4 l4_6 l6_7
private lemma o329 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 8→False:=k5 g 2 3 4 6 8 l2_3 l3_4 l4_6 l6_8
private lemma o330 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 11→False:=k5 g 2 3 4 6 11 l2_3 l3_4 l4_6 l6_11
private lemma o331 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 2 3 4 7 10 l2_3 l3_4 l4_7 l7_10
private lemma o332 (g:Ctx):T g 2 3 4→T g 3 4 8→T g 4 8 10→False:=k5 g 2 3 4 8 10 l2_3 l3_4 l4_8 l8_10
private lemma o333 (g:Ctx):T g 2 3 4→T g 3 4 10→T g 4 10 13→False:=k5 g 2 3 4 10 13 l2_3 l3_4 l4_10 l10_13
private lemma o334 (g:Ctx):T g 2 3 5→T g 3 5 6→T g 5 6 7→False:=k5 g 2 3 5 6 7 l2_3 l3_5 l5_6 l6_7
private lemma o335 (g:Ctx):T g 2 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 2 3 5 8 10 l2_3 l3_5 l5_8 l8_10
private lemma o336 (g:Ctx):T g 2 3 5→T g 3 5 10→T g 5 10 13→False:=k5 g 2 3 5 10 13 l2_3 l3_5 l5_10 l10_13
private lemma o337 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 2 3 6 7 10 l2_3 l3_6 l6_7 l7_10
private lemma o338 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 12→False:=k5 g 2 3 6 7 12 l2_3 l3_6 l6_7 l7_12
private lemma o339 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 13→False:=k5 g 2 3 6 7 13 l2_3 l3_6 l6_7 l7_13
private lemma o340 (g:Ctx):T g 2 3 6→T g 3 6 8→T g 6 8 10→False:=k5 g 2 3 6 8 10 l2_3 l3_6 l6_8 l8_10
private lemma o341 (g:Ctx):T g 2 3 6→T g 3 6 9→T g 6 9 11→False:=k5 g 2 3 6 9 11 l2_3 l3_6 l6_9 l9_11
private lemma o342 (g:Ctx):T g 2 3 6→T g 3 6 11→T g 6 11 12→False:=k5 g 2 3 6 11 12 l2_3 l3_6 l6_11 l11_12
private lemma o343 (g:Ctx):T g 2 3 6→T g 3 6 11→T g 6 11 13→False:=k5 g 2 3 6 11 13 l2_3 l3_6 l6_11 l11_13
private lemma o344 (g:Ctx):T g 2 3 6→T g 3 6 12→T g 6 12 13→False:=k5 g 2 3 6 12 13 l2_3 l3_6 l6_12 l12_13
private lemma o345 (g:Ctx):T g 2 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 2 3 7 8 10 l2_3 l3_7 l7_8 l8_10
private lemma o346 (g:Ctx):T g 2 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 2 3 7 10 13 l2_3 l3_7 l7_10 l10_13
private lemma o347 (g:Ctx):T g 2 3 9→T g 3 9 11→T g 9 11 12→False:=k5 g 2 3 9 11 12 l2_3 l3_9 l9_11 l11_12
private lemma o348 (g:Ctx):T g 2 3 11→T g 3 11 12→T g 11 12 13→False:=k5 g 2 3 11 12 13 l2_3 l3_11 l11_12 l12_13
private lemma o349 (g:Ctx):T g 2 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 2 4 5 8 10 l2_4 l4_5 l5_8 l8_10
private lemma o350 (g:Ctx):T g 2 4 5→T g 4 5 12→T g 5 12 13→False:=k5 g 2 4 5 12 13 l2_4 l4_5 l5_12 l12_13
private lemma o351 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 2 4 6 7 10 l2_4 l4_6 l6_7 l7_10
private lemma o352 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 13→False:=k5 g 2 4 6 7 13 l2_4 l4_6 l6_7 l7_13
private lemma o353 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 2 4 6 8 10 l2_4 l4_6 l6_8 l8_10
private lemma o354 (g:Ctx):T g 2 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 2 4 6 9 11 l2_4 l4_6 l6_9 l9_11
private lemma o355 (g:Ctx):T g 2 4 6→T g 4 6 11→T g 6 11 12→False:=k5 g 2 4 6 11 12 l2_4 l4_6 l6_11 l11_12
private lemma o356 (g:Ctx):T g 2 4 6→T g 4 6 12→T g 6 12 13→False:=k5 g 2 4 6 12 13 l2_4 l4_6 l6_12 l12_13
private lemma o357 (g:Ctx):T g 2 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 2 4 7 8 10 l2_4 l4_7 l7_8 l8_10
private lemma o358 (g:Ctx):T g 2 4 7→T g 4 7 10→T g 7 10 13→False:=k5 g 2 4 7 10 13 l2_4 l4_7 l7_10 l10_13
private lemma o359 (g:Ctx):T g 2 4 7→T g 4 7 12→T g 7 12 13→False:=k5 g 2 4 7 12 13 l2_4 l4_7 l7_12 l12_13
private lemma o360 (g:Ctx):T g 2 4 8→T g 4 8 12→T g 8 12 13→False:=k5 g 2 4 8 12 13 l2_4 l4_8 l8_12 l12_13
private lemma o361 (g:Ctx):T g 2 4 8→T g 4 8 13→T g 8 13 15→False:=k5 g 2 4 8 13 15 l2_4 l4_8 l8_13 l13_15
private lemma o362 (g:Ctx):T g 2 4 10→T g 4 10 11→T g 10 11 12→False:=k5 g 2 4 10 11 12 l2_4 l4_10 l10_11 l11_12
private lemma o363 (g:Ctx):T g 2 4 10→T g 4 10 12→T g 10 12 13→False:=k5 g 2 4 10 12 13 l2_4 l4_10 l10_12 l12_13
private lemma o364 (g:Ctx):T g 2 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 2 5 7 8 10 l2_5 l5_7 l7_8 l8_10
private lemma o365 (g:Ctx):T g 2 5 8→T g 5 8 11→T g 8 11 12→False:=k5 g 2 5 8 11 12 l2_5 l5_8 l8_11 l11_12
private lemma o366 (g:Ctx):T g 2 5 8→T g 5 8 13→T g 8 13 14→False:=k5 g 2 5 8 13 14 l2_5 l5_8 l8_13 l13_14
private lemma o367 (g:Ctx):T g 2 5 10→T g 5 10 12→T g 10 12 13→False:=k5 g 2 5 10 12 13 l2_5 l5_10 l10_12 l12_13
private lemma o368 (g:Ctx):T g 2 5 10→T g 5 10 13→T g 10 13 14→False:=k5 g 2 5 10 13 14 l2_5 l5_10 l10_13 l13_14
private lemma o369 (g:Ctx):T g 2 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 2 6 8 12 13 l2_6 l6_8 l8_12 l12_13
private lemma o370 (g:Ctx):T g 2 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 2 6 9 11 12 l2_6 l6_9 l9_11 l11_12
private lemma o371 (g:Ctx):T g 2 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 2 6 9 11 13 l2_6 l6_9 l9_11 l11_13
private lemma o372 (g:Ctx):T g 2 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 2 7 8 10 12 l2_7 l7_8 l8_10 l10_12
private lemma o373 (g:Ctx):T g 2 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 2 7 8 12 13 l2_7 l7_8 l8_12 l12_13
private lemma o374 (g:Ctx):T g 2 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 2 7 8 13 14 l2_7 l7_8 l8_13 l13_14
private lemma o375 (g:Ctx):T g 2 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 2 7 10 12 13 l2_7 l7_10 l10_12 l12_13
private lemma o376 (g:Ctx):T g 2 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 2 7 10 13 14 l2_7 l7_10 l10_13 l13_14
private lemma o377 (g:Ctx):T g 3 4 5→T g 4 5 6→T g 5 6 7→False:=k5 g 3 4 5 6 7 l3_4 l4_5 l5_6 l6_7
private lemma o378 (g:Ctx):T g 3 4 5→T g 4 5 7→T g 5 7 8→False:=k5 g 3 4 5 7 8 l3_4 l4_5 l5_7 l7_8
private lemma o379 (g:Ctx):T g 3 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 3 4 5 8 10 l3_4 l4_5 l5_8 l8_10
private lemma o380 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 3 4 6 7 10 l3_4 l4_6 l6_7 l7_10
private lemma o381 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 12→False:=k5 g 3 4 6 7 12 l3_4 l4_6 l6_7 l7_12
private lemma o382 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 13→False:=k5 g 3 4 6 7 13 l3_4 l4_6 l6_7 l7_13
private lemma o383 (g:Ctx):T g 3 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 3 4 6 8 10 l3_4 l4_6 l6_8 l8_10
private lemma o384 (g:Ctx):T g 3 4 6→T g 4 6 11→T g 6 11 12→False:=k5 g 3 4 6 11 12 l3_4 l4_6 l6_11 l11_12
private lemma o385 (g:Ctx):T g 3 4 6→T g 4 6 12→T g 6 12 13→False:=k5 g 3 4 6 12 13 l3_4 l4_6 l6_12 l12_13
private lemma o386 (g:Ctx):T g 3 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 3 4 7 8 10 l3_4 l4_7 l7_8 l8_10
private lemma o387 (g:Ctx):T g 3 4 9→T g 4 9 11→T g 9 11 13→False:=k5 g 3 4 9 11 13 l3_4 l4_9 l9_11 l11_13
private lemma o388 (g:Ctx):T g 3 4 11→T g 4 11 12→T g 11 12 13→False:=k5 g 3 4 11 12 13 l3_4 l4_11 l11_12 l12_13
private lemma o389 (g:Ctx):T g 3 5 6→T g 5 6 7→T g 6 7 10→False:=k5 g 3 5 6 7 10 l3_5 l5_6 l6_7 l7_10
private lemma o390 (g:Ctx):T g 3 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 3 5 7 8 10 l3_5 l5_7 l7_8 l8_10
private lemma o391 (g:Ctx):T g 3 5 8→T g 5 8 11→T g 8 11 12→False:=k5 g 3 5 8 11 12 l3_5 l5_8 l8_11 l11_12
private lemma o392 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 3 6 9 11 12 l3_6 l6_9 l9_11 l11_12
private lemma o393 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 3 6 9 11 13 l3_6 l6_9 l9_11 l11_13
private lemma o394 (g:Ctx):T g 3 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 3 6 11 12 13 l3_6 l6_11 l11_12 l12_13
private lemma o395 (g:Ctx):T g 3 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 3 8 11 12 13 l3_8 l8_11 l11_12 l12_13
private lemma o396 (g:Ctx):T g 3 10 11→T g 10 11 12→T g 11 12 13→False:=k5 g 3 10 11 12 13 l3_10 l10_11 l11_12 l12_13
private lemma o397 (g:Ctx):T g 4 5 6→T g 5 6 7→T g 6 7 10→False:=k5 g 4 5 6 7 10 l4_5 l5_6 l6_7 l7_10
private lemma o398 (g:Ctx):T g 4 5 6→T g 5 6 8→T g 6 8 10→False:=k5 g 4 5 6 8 10 l4_5 l5_6 l6_8 l8_10
private lemma o399 (g:Ctx):T g 4 5 7→T g 5 7 8→T g 7 8 10→False:=k5 g 4 5 7 8 10 l4_5 l5_7 l7_8 l8_10
private lemma o400 (g:Ctx):T g 4 5 8→T g 5 8 11→T g 8 11 12→False:=k5 g 4 5 8 11 12 l4_5 l5_8 l8_11 l11_12
private lemma o401 (g:Ctx):T g 4 5 8→T g 5 8 11→T g 8 11 13→False:=k5 g 4 5 8 11 13 l4_5 l5_8 l8_11 l11_13
private lemma o402 (g:Ctx):T g 4 5 8→T g 5 8 12→T g 8 12 13→False:=k5 g 4 5 8 12 13 l4_5 l5_8 l8_12 l12_13
private lemma o403 (g:Ctx):T g 4 5 8→T g 5 8 13→T g 8 13 15→False:=k5 g 4 5 8 13 15 l4_5 l5_8 l8_13 l13_15
private lemma o404 (g:Ctx):T g 4 5 10→T g 5 10 12→T g 10 12 13→False:=k5 g 4 5 10 12 13 l4_5 l5_10 l10_12 l12_13
private lemma o405 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 4 6 9 11 12 l4_6 l6_9 l9_11 l11_12
private lemma o406 (g:Ctx):T g 4 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 4 6 11 12 13 l4_6 l6_11 l11_12 l12_13
private lemma o407 (g:Ctx):T g 4 6 12→T g 6 12 13→T g 12 13 15→False:=k5 g 4 6 12 13 15 l4_6 l6_12 l12_13 l13_15
private lemma o408 (g:Ctx):T g 4 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 4 7 11 12 13 l4_7 l7_11 l11_12 l12_13
private lemma o409 (g:Ctx):T g 4 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 4 8 11 12 13 l4_8 l8_11 l11_12 l12_13
private lemma o410 (g:Ctx):T g 4 9 11→T g 9 11 13→T g 11 13 14→False:=k5 g 4 9 11 13 14 l4_9 l9_11 l11_13 l13_14
private lemma o411 (g:Ctx):T g 4 10 12→T g 10 12 13→T g 12 13 15→False:=k5 g 4 10 12 13 15 l4_10 l10_12 l12_13 l13_15
private lemma o412 (g:Ctx):T g 4 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 4 10 13 14 15 l4_10 l10_13 l13_14 l14_15
private lemma o413 (g:Ctx):T g 5 6 7→T g 6 7 10→T g 7 10 12→False:=k5 g 5 6 7 10 12 l5_6 l6_7 l7_10 l10_12
private lemma o414 (g:Ctx):T g 5 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 5 6 8 12 13 l5_6 l6_8 l8_12 l12_13
private lemma o415 (g:Ctx):T g 5 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 5 6 11 12 13 l5_6 l6_11 l11_12 l12_13
private lemma o416 (g:Ctx):T g 5 6 12→T g 6 12 13→T g 12 13 15→False:=k5 g 5 6 12 13 15 l5_6 l6_12 l12_13 l13_15
private lemma o417 (g:Ctx):T g 5 6 13→T g 6 13 14→T g 13 14 15→False:=k5 g 5 6 13 14 15 l5_6 l6_13 l13_14 l14_15
private lemma o418 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 5 7 8 10 12 l5_7 l7_8 l8_10 l10_12
private lemma o419 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 5 7 8 10 13 l5_7 l7_8 l8_10 l10_13
private lemma o420 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 14→False:=k5 g 5 7 8 10 14 l5_7 l7_8 l8_10 l10_14
private lemma o421 (g:Ctx):T g 5 7 8→T g 7 8 10→T g 8 10 15→False:=k5 g 5 7 8 10 15 l5_7 l7_8 l8_10 l10_15
private lemma o422 (g:Ctx):T g 5 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 5 7 8 12 13 l5_7 l7_8 l8_12 l12_13
private lemma o423 (g:Ctx):T g 5 7 8→T g 7 8 12→T g 8 12 14→False:=k5 g 5 7 8 12 14 l5_7 l7_8 l8_12 l12_14
private lemma o424 (g:Ctx):T g 5 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 5 7 8 13 14 l5_7 l7_8 l8_13 l13_14
private lemma o425 (g:Ctx):T g 5 7 8→T g 7 8 13→T g 8 13 15→False:=k5 g 5 7 8 13 15 l5_7 l7_8 l8_13 l13_15
private lemma o426 (g:Ctx):T g 5 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 5 7 10 12 13 l5_7 l7_10 l10_12 l12_13
private lemma o427 (g:Ctx):T g 5 7 10→T g 7 10 12→T g 10 12 15→False:=k5 g 5 7 10 12 15 l5_7 l7_10 l10_12 l12_15
private lemma o428 (g:Ctx):T g 5 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 5 7 10 13 14 l5_7 l7_10 l10_13 l13_14
private lemma o429 (g:Ctx):T g 5 7 10→T g 7 10 13→T g 10 13 15→False:=k5 g 5 7 10 13 15 l5_7 l7_10 l10_13 l13_15
private lemma o430 (g:Ctx):T g 5 7 10→T g 7 10 14→T g 10 14 15→False:=k5 g 5 7 10 14 15 l5_7 l7_10 l10_14 l14_15
private lemma o431 (g:Ctx):T g 5 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 5 7 11 12 13 l5_7 l7_11 l11_12 l12_13
private lemma o432 (g:Ctx):T g 5 7 11→T g 7 11 12→T g 11 12 14→False:=k5 g 5 7 11 12 14 l5_7 l7_11 l11_12 l12_14
private lemma o433 (g:Ctx):T g 5 7 12→T g 7 12 13→T g 12 13 15→False:=k5 g 5 7 12 13 15 l5_7 l7_12 l12_13 l13_15
private lemma o434 (g:Ctx):T g 5 7 13→T g 7 13 14→T g 13 14 15→False:=k5 g 5 7 13 14 15 l5_7 l7_13 l13_14 l14_15
private lemma o435 (g:Ctx):T g 5 8 9→T g 8 9 11→T g 9 11 12→False:=k5 g 5 8 9 11 12 l5_8 l8_9 l9_11 l11_12
private lemma o436 (g:Ctx):T g 5 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 5 8 11 12 13 l5_8 l8_11 l11_12 l12_13
private lemma o437 (g:Ctx):T g 5 8 11→T g 8 11 12→T g 11 12 15→False:=k5 g 5 8 11 12 15 l5_8 l8_11 l11_12 l12_15
private lemma o438 (g:Ctx):T g 5 8 11→T g 8 11 13→T g 11 13 14→False:=k5 g 5 8 11 13 14 l5_8 l8_11 l11_13 l13_14
private lemma o439 (g:Ctx):T g 5 8 11→T g 8 11 13→T g 11 13 15→False:=k5 g 5 8 11 13 15 l5_8 l8_11 l11_13 l13_15
private lemma o440 (g:Ctx):T g 5 8 11→T g 8 11 14→T g 11 14 15→False:=k5 g 5 8 11 14 15 l5_8 l8_11 l11_14 l14_15
private lemma o441 (g:Ctx):T g 5 8 12→T g 8 12 13→T g 12 13 15→False:=k5 g 5 8 12 13 15 l5_8 l8_12 l12_13 l13_15
private lemma o442 (g:Ctx):T g 5 8 12→T g 8 12 14→T g 12 14 15→False:=k5 g 5 8 12 14 15 l5_8 l8_12 l12_14 l14_15
private lemma o443 (g:Ctx):T g 5 8 13→T g 8 13 14→T g 13 14 15→False:=k5 g 5 8 13 14 15 l5_8 l8_13 l13_14 l14_15
private lemma o444 (g:Ctx):T g 5 10 12→T g 10 12 13→T g 12 13 15→False:=k5 g 5 10 12 13 15 l5_10 l10_12 l12_13 l13_15
private lemma o445 (g:Ctx):T g 5 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 5 10 13 14 15 l5_10 l10_13 l13_14 l14_15
private lemma o446 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 6 9 11 12 13 l6_9 l9_11 l11_12 l12_13
private lemma o447 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 14→False:=k5 g 6 9 11 12 14 l6_9 l9_11 l11_12 l12_14
private lemma o448 (g:Ctx):T g 6 9 13→T g 9 13 14→T g 13 14 15→False:=k5 g 6 9 13 14 15 l6_9 l9_13 l13_14 l14_15
private lemma o449 (g:Ctx):T g 6 11 13→T g 11 13 14→T g 13 14 15→False:=k5 g 6 11 13 14 15 l6_11 l11_13 l13_14 l14_15
private lemma o450 (g:Ctx):T g 7 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 7 10 13 14 15 l7_10 l10_13 l13_14 l14_15
private lemma o451 (g:Ctx):T g 8 9 12→T g 9 12 14→T g 12 14 15→False:=k5 g 8 9 12 14 15 l8_9 l9_12 l12_14 l14_15
private lemma o452 (g:Ctx):T g 8 9 13→T g 9 13 14→T g 13 14 15→False:=k5 g 8 9 13 14 15 l8_9 l9_13 l13_14 l14_15
private lemma o453 (g:Ctx):T g 8 11 12→T g 11 12 13→T g 12 13 15→False:=k5 g 8 11 12 13 15 l8_11 l11_12 l12_13 l13_15
private lemma o454 (g:Ctx):T g 8 11 12→T g 11 12 14→T g 12 14 15→False:=k5 g 8 11 12 14 15 l8_11 l11_12 l12_14 l14_15
private lemma o455 (g:Ctx):T g 8 11 13→T g 11 13 14→T g 13 14 15→False:=k5 g 8 11 13 14 15 l8_11 l11_13 l13_14 l14_15
private lemma o456 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 9→False:=k6 g 0 1 2 3 4 9 l0_1 l1_2 l2_3 l3_4 l4_9
private lemma o457 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 12→False:=k6 g 0 1 2 3 4 12 l0_1 l1_2 l2_3 l3_4 l4_12
private lemma o458 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 14→False:=k6 g 0 1 2 3 4 14 l0_1 l1_2 l2_3 l3_4 l4_14
private lemma o459 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 6→F g 3 6 9→False:=k6 g 0 1 2 3 6 9 l0_1 l1_2 l2_3 l3_6 l6_9
private lemma o460 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 7→F g 3 7 9→False:=k6 g 0 1 2 3 7 9 l0_1 l1_2 l2_3 l3_7 l7_9
private lemma o461 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 12→False:=k6 g 0 1 2 3 9 12 l0_1 l1_2 l2_3 l3_9 l9_12
private lemma o462 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 13→False:=k6 g 0 1 2 3 9 13 l0_1 l1_2 l2_3 l3_9 l9_13
private lemma o463 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 14→False:=k6 g 0 1 2 3 9 14 l0_1 l1_2 l2_3 l3_9 l9_14
private lemma o464 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 15→False:=k6 g 0 1 2 3 9 15 l0_1 l1_2 l2_3 l3_9 l9_15
private lemma o465 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 14→False:=k6 g 0 1 2 3 12 14 l0_1 l1_2 l2_3 l3_12 l12_14
private lemma o466 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 15→False:=k6 g 0 1 2 3 12 15 l0_1 l1_2 l2_3 l3_12 l12_15
private lemma o467 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 14→F g 3 14 15→False:=k6 g 0 1 2 3 14 15 l0_1 l1_2 l2_3 l3_14 l14_15
private lemma o468 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=k6 g 0 1 2 4 6 9 l0_1 l1_2 l2_4 l4_6 l6_9
private lemma o469 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 7→F g 4 7 9→False:=k6 g 0 1 2 4 7 9 l0_1 l1_2 l2_4 l4_7 l7_9
private lemma o470 (g:Ctx):F g 0 1 2→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=k6 g 0 1 2 5 6 9 l0_1 l1_2 l2_5 l5_6 l6_9
private lemma o471 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 9→F g 6 9 12→False:=k6 g 0 1 2 6 9 12 l0_1 l1_2 l2_6 l6_9 l9_12
private lemma o472 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 9→F g 6 9 13→False:=k6 g 0 1 2 6 9 13 l0_1 l1_2 l2_6 l6_9 l9_13
private lemma o473 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 9→F g 6 9 14→False:=k6 g 0 1 2 6 9 14 l0_1 l1_2 l2_6 l6_9 l9_14
private lemma o474 (g:Ctx):F g 0 1 2→F g 1 2 7→F g 2 7 8→F g 7 8 9→False:=k6 g 0 1 2 7 8 9 l0_1 l1_2 l2_7 l7_8 l8_9
private lemma o475 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 11→F g 9 11 12→False:=k6 g 0 1 2 9 11 12 l0_1 l1_2 l2_9 l9_11 l11_12
private lemma o476 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 11→F g 9 11 14→False:=k6 g 0 1 2 9 11 14 l0_1 l1_2 l2_9 l9_11 l11_14
private lemma o477 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 1 3 4 6 9 l0_1 l1_3 l3_4 l4_6 l6_9
private lemma o478 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 9→F g 4 9 12→False:=k6 g 0 1 3 4 9 12 l0_1 l1_3 l3_4 l4_9 l9_12
private lemma o479 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 0 1 3 4 9 14 l0_1 l1_3 l3_4 l4_9 l9_14
private lemma o480 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 12→F g 4 12 14→False:=k6 g 0 1 3 4 12 14 l0_1 l1_3 l3_4 l4_12 l12_14
private lemma o481 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 12→F g 4 12 15→False:=k6 g 0 1 3 4 12 15 l0_1 l1_3 l3_4 l4_12 l12_15
private lemma o482 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 0 1 3 4 14 15 l0_1 l1_3 l3_4 l4_14 l14_15
private lemma o483 (g:Ctx):F g 0 1 3→F g 1 3 7→F g 3 7 8→F g 7 8 9→False:=k6 g 0 1 3 7 8 9 l0_1 l1_3 l3_7 l7_8 l8_9
private lemma o484 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 0 1 3 9 11 12 l0_1 l1_3 l3_9 l9_11 l11_12
private lemma o485 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 14→False:=k6 g 0 1 3 9 11 14 l0_1 l1_3 l3_9 l9_11 l11_14
private lemma o486 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 0 1 3 9 14 15 l0_1 l1_3 l3_9 l9_14 l14_15
private lemma o487 (g:Ctx):F g 0 1 3→F g 1 3 11→F g 3 11 13→F g 11 13 14→False:=k6 g 0 1 3 11 13 14 l0_1 l1_3 l3_11 l11_13 l13_14
private lemma o488 (g:Ctx):F g 0 1 3→F g 1 3 12→F g 3 12 14→F g 12 14 15→False:=k6 g 0 1 3 12 14 15 l0_1 l1_3 l3_12 l12_14 l14_15
private lemma o489 (g:Ctx):F g 0 1 4→F g 1 4 6→F g 4 6 9→F g 6 9 12→False:=k6 g 0 1 4 6 9 12 l0_1 l1_4 l4_6 l6_9 l9_12
private lemma o490 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 1 4 9 11 12 l0_1 l1_4 l4_9 l9_11 l11_12
private lemma o491 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 0 1 4 9 11 14 l0_1 l1_4 l4_9 l9_11 l11_14
private lemma o492 (g:Ctx):F g 0 1 4→F g 1 4 12→F g 4 12 13→F g 12 13 14→False:=k6 g 0 1 4 12 13 14 l0_1 l1_4 l4_12 l12_13 l13_14
private lemma o493 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 1 9 11 12 14 l0_1 l1_9 l9_11 l11_12 l12_14
private lemma o494 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 1 9 11 12 15 l0_1 l1_9 l9_11 l11_12 l12_15
private lemma o495 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 1 9 11 13 14 l0_1 l1_9 l9_11 l11_13 l13_14
private lemma o496 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 1 9 11 14 15 l0_1 l1_9 l9_11 l11_14 l14_15
private lemma o497 (g:Ctx):F g 0 1 9→F g 1 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 1 9 12 13 14 l0_1 l1_9 l9_12 l12_13 l13_14
private lemma o498 (g:Ctx):F g 0 1 9→F g 1 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 0 1 9 12 14 15 l0_1 l1_9 l9_12 l12_14 l14_15
private lemma o499 (g:Ctx):F g 0 1 12→F g 1 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 1 12 13 14 15 l0_1 l1_12 l12_13 l13_14 l14_15
private lemma o500 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 2 3 4 6 9 l0_2 l2_3 l3_4 l4_6 l6_9
private lemma o501 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 7→F g 4 7 9→False:=k6 g 0 2 3 4 7 9 l0_2 l2_3 l3_4 l4_7 l7_9
private lemma o502 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 12→False:=k6 g 0 2 3 4 9 12 l0_2 l2_3 l3_4 l4_9 l9_12
private lemma o503 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 0 2 3 4 9 14 l0_2 l2_3 l3_4 l4_9 l9_14
private lemma o504 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 15→False:=k6 g 0 2 3 4 9 15 l0_2 l2_3 l3_4 l4_9 l9_15
private lemma o505 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 14→False:=k6 g 0 2 3 4 12 14 l0_2 l2_3 l3_4 l4_12 l12_14
private lemma o506 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 15→False:=k6 g 0 2 3 4 12 15 l0_2 l2_3 l3_4 l4_12 l12_15
private lemma o507 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 0 2 3 4 14 15 l0_2 l2_3 l3_4 l4_14 l14_15
private lemma o508 (g:Ctx):F g 0 2 3→F g 2 3 5→F g 3 5 7→F g 5 7 9→False:=k6 g 0 2 3 5 7 9 l0_2 l2_3 l3_5 l5_7 l7_9
private lemma o509 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 13→False:=k6 g 0 2 3 9 12 13 l0_2 l2_3 l3_9 l9_12 l12_13
private lemma o510 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 14→False:=k6 g 0 2 3 9 12 14 l0_2 l2_3 l3_9 l9_12 l12_14
private lemma o511 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 13→F g 9 13 14→False:=k6 g 0 2 3 9 13 14 l0_2 l2_3 l3_9 l9_13 l13_14
private lemma o512 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 0 2 3 9 14 15 l0_2 l2_3 l3_9 l9_14 l14_15
private lemma o513 (g:Ctx):F g 0 2 3→F g 2 3 11→F g 3 11 13→F g 11 13 14→False:=k6 g 0 2 3 11 13 14 l0_2 l2_3 l3_11 l11_13 l13_14
private lemma o514 (g:Ctx):F g 0 2 3→F g 2 3 12→F g 3 12 13→F g 12 13 14→False:=k6 g 0 2 3 12 13 14 l0_2 l2_3 l3_12 l12_13 l13_14
private lemma o515 (g:Ctx):F g 0 2 3→F g 2 3 12→F g 3 12 14→F g 12 14 15→False:=k6 g 0 2 3 12 14 15 l0_2 l2_3 l3_12 l12_14 l14_15
private lemma o516 (g:Ctx):F g 0 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 2 4 9 11 12 l0_2 l2_4 l4_9 l9_11 l11_12
private lemma o517 (g:Ctx):F g 0 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 0 2 5 6 9 12 l0_2 l2_5 l5_6 l6_9 l9_12
private lemma o518 (g:Ctx):F g 0 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 13→False:=k6 g 0 2 5 6 9 13 l0_2 l2_5 l5_6 l6_9 l9_13
private lemma o519 (g:Ctx):F g 0 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 0 2 5 6 9 14 l0_2 l2_5 l5_6 l6_9 l9_14
private lemma o520 (g:Ctx):F g 0 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 15→False:=k6 g 0 2 5 6 9 15 l0_2 l2_5 l5_6 l6_9 l9_15
private lemma o521 (g:Ctx):F g 0 2 5→F g 2 5 7→F g 5 7 9→F g 7 9 14→False:=k6 g 0 2 5 7 9 14 l0_2 l2_5 l5_7 l7_9 l9_14
private lemma o522 (g:Ctx):F g 0 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 2 9 11 12 14 l0_2 l2_9 l9_11 l11_12 l12_14
private lemma o523 (g:Ctx):F g 0 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 2 9 11 12 15 l0_2 l2_9 l9_11 l11_12 l12_15
private lemma o524 (g:Ctx):F g 0 2 9→F g 2 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 2 9 11 13 14 l0_2 l2_9 l9_11 l11_13 l13_14
private lemma o525 (g:Ctx):F g 0 2 9→F g 2 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 2 9 12 13 14 l0_2 l2_9 l9_12 l12_13 l13_14
private lemma o526 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 3 4 9 11 12 l0_3 l3_4 l4_9 l9_11 l11_12
private lemma o527 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 0 3 4 9 11 14 l0_3 l3_4 l4_9 l9_11 l11_14
private lemma o528 (g:Ctx):F g 0 3 6→F g 3 6 8→F g 6 8 9→F g 8 9 15→False:=k6 g 0 3 6 8 9 15 l0_3 l3_6 l6_8 l8_9 l9_15
private lemma o529 (g:Ctx):F g 0 3 6→F g 3 6 11→F g 6 11 12→F g 11 12 15→False:=k6 g 0 3 6 11 12 15 l0_3 l3_6 l6_11 l11_12 l12_15
private lemma o530 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 3 9 11 12 14 l0_3 l3_9 l9_11 l11_12 l12_14
private lemma o531 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 3 9 11 12 15 l0_3 l3_9 l9_11 l11_12 l12_15
private lemma o532 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 3 9 11 13 14 l0_3 l3_9 l9_11 l11_13 l13_14
private lemma o533 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 3 9 11 14 15 l0_3 l3_9 l9_11 l11_14 l14_15
private lemma o534 (g:Ctx):F g 0 3 12→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 3 12 13 14 15 l0_3 l3_12 l12_13 l13_14 l14_15
private lemma o535 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 4 9 11 12 14 l0_4 l4_9 l9_11 l11_12 l12_14
private lemma o536 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 4 9 11 13 14 l0_4 l4_9 l9_11 l11_13 l13_14
private lemma o537 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 4 9 11 14 15 l0_4 l4_9 l9_11 l11_14 l14_15
private lemma o538 (g:Ctx):F g 0 5 6→F g 5 6 9→F g 6 9 12→F g 9 12 14→False:=k6 g 0 5 6 9 12 14 l0_5 l5_6 l6_9 l9_12 l12_14
private lemma o539 (g:Ctx):F g 0 5 6→F g 5 6 9→F g 6 9 12→F g 9 12 15→False:=k6 g 0 5 6 9 12 15 l0_5 l5_6 l6_9 l9_12 l12_15
private lemma o540 (g:Ctx):F g 0 5 6→F g 5 6 9→F g 6 9 13→F g 9 13 14→False:=k6 g 0 5 6 9 13 14 l0_5 l5_6 l6_9 l9_13 l13_14
private lemma o541 (g:Ctx):F g 0 5 6→F g 5 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 0 5 6 9 14 15 l0_5 l5_6 l6_9 l9_14 l14_15
private lemma o542 (g:Ctx):F g 0 5 6→F g 5 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 0 5 6 12 13 14 l0_5 l5_6 l6_12 l12_13 l13_14
private lemma o543 (g:Ctx):F g 0 5 6→F g 5 6 12→F g 6 12 14→F g 12 14 15→False:=k6 g 0 5 6 12 14 15 l0_5 l5_6 l6_12 l12_14 l14_15
private lemma o544 (g:Ctx):F g 0 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 0 6 7 8 11 12 l0_6 l6_7 l7_8 l8_11 l11_12
private lemma o545 (g:Ctx):F g 0 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 0 9 11 12 13 14 l0_9 l9_11 l11_12 l12_13 l13_14
private lemma o546 (g:Ctx):F g 0 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 0 9 11 12 14 15 l0_9 l9_11 l11_12 l12_14 l14_15
private lemma o547 (g:Ctx):F g 0 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 0 9 11 13 14 15 l0_9 l9_11 l11_13 l13_14 l14_15
private lemma o548 (g:Ctx):F g 0 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 9 12 13 14 15 l0_9 l9_12 l12_13 l13_14 l14_15
private lemma o549 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 5→F g 4 5 7→False:=k6 g 1 2 3 4 5 7 l1_2 l2_3 l3_4 l4_5 l5_7
private lemma o550 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 1 2 3 4 6 9 l1_2 l2_3 l3_4 l4_6 l6_9
private lemma o551 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 8→F g 4 8 11→False:=k6 g 1 2 3 4 8 11 l1_2 l2_3 l3_4 l4_8 l8_11
private lemma o552 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 11→False:=k6 g 1 2 3 4 9 11 l1_2 l2_3 l3_4 l4_9 l9_11
private lemma o553 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 12→False:=k6 g 1 2 3 4 9 12 l1_2 l2_3 l3_4 l4_9 l9_12
private lemma o554 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 1 2 3 4 9 14 l1_2 l2_3 l3_4 l4_9 l9_14
private lemma o555 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 15→False:=k6 g 1 2 3 4 9 15 l1_2 l2_3 l3_4 l4_9 l9_15
private lemma o556 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 14→False:=k6 g 1 2 3 4 12 14 l1_2 l2_3 l3_4 l4_12 l12_14
private lemma o557 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 12→F g 4 12 15→False:=k6 g 1 2 3 4 12 15 l1_2 l2_3 l3_4 l4_12 l12_15
private lemma o558 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 14→F g 4 14 15→False:=k6 g 1 2 3 4 14 15 l1_2 l2_3 l3_4 l4_14 l14_15
private lemma o559 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 6→F g 5 6 9→False:=k6 g 1 2 3 5 6 9 l1_2 l2_3 l3_5 l5_6 l6_9
private lemma o560 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 7→F g 5 7 9→False:=k6 g 1 2 3 5 7 9 l1_2 l2_3 l3_5 l5_7 l7_9
private lemma o561 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 8→F g 6 8 9→False:=k6 g 1 2 3 6 8 9 l1_2 l2_3 l3_6 l6_8 l8_9
private lemma o562 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 12→False:=k6 g 1 2 3 6 9 12 l1_2 l2_3 l3_6 l6_9 l9_12
private lemma o563 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 13→False:=k6 g 1 2 3 6 9 13 l1_2 l2_3 l3_6 l6_9 l9_13
private lemma o564 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 14→False:=k6 g 1 2 3 6 9 14 l1_2 l2_3 l3_6 l6_9 l9_14
private lemma o565 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 15→False:=k6 g 1 2 3 6 9 15 l1_2 l2_3 l3_6 l6_9 l9_15
private lemma o566 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 10→F g 6 10 11→False:=k6 g 1 2 3 6 10 11 l1_2 l2_3 l3_6 l6_10 l10_11
private lemma o567 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 11→F g 6 11 12→False:=k6 g 1 2 3 6 11 12 l1_2 l2_3 l3_6 l6_11 l11_12
private lemma o568 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 1 2 3 9 11 12 l1_2 l2_3 l3_9 l9_11 l11_12
private lemma o569 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 13→False:=k6 g 1 2 3 9 11 13 l1_2 l2_3 l3_9 l9_11 l11_13
private lemma o570 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 14→False:=k6 g 1 2 3 9 11 14 l1_2 l2_3 l3_9 l9_11 l11_14
private lemma o571 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 14→False:=k6 g 1 2 3 9 12 14 l1_2 l2_3 l3_9 l9_12 l12_14
private lemma o572 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 15→False:=k6 g 1 2 3 9 12 15 l1_2 l2_3 l3_9 l9_12 l12_15
private lemma o573 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 13→F g 9 13 14→False:=k6 g 1 2 3 9 13 14 l1_2 l2_3 l3_9 l9_13 l13_14
private lemma o574 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 1 2 3 9 14 15 l1_2 l2_3 l3_9 l9_14 l14_15
private lemma o575 (g:Ctx):F g 1 2 3→F g 2 3 12→F g 3 12 13→F g 12 13 14→False:=k6 g 1 2 3 12 13 14 l1_2 l2_3 l3_12 l12_13 l13_14
private lemma o576 (g:Ctx):F g 1 2 3→F g 2 3 12→F g 3 12 14→F g 12 14 15→False:=k6 g 1 2 3 12 14 15 l1_2 l2_3 l3_12 l12_14 l14_15
private lemma o577 (g:Ctx):F g 1 2 4→F g 2 4 5→F g 4 5 6→F g 5 6 9→False:=k6 g 1 2 4 5 6 9 l1_2 l2_4 l4_5 l5_6 l6_9
private lemma o578 (g:Ctx):F g 1 2 4→F g 2 4 5→F g 4 5 7→F g 5 7 9→False:=k6 g 1 2 4 5 7 9 l1_2 l2_4 l4_5 l5_7 l7_9
private lemma o579 (g:Ctx):F g 1 2 4→F g 2 4 5→F g 4 5 10→F g 5 10 12→False:=k6 g 1 2 4 5 10 12 l1_2 l2_4 l4_5 l5_10 l10_12
private lemma o580 (g:Ctx):F g 1 2 4→F g 2 4 5→F g 4 5 10→F g 5 10 13→False:=k6 g 1 2 4 5 10 13 l1_2 l2_4 l4_5 l5_10 l10_13
private lemma o581 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 8→F g 6 8 9→False:=k6 g 1 2 4 6 8 9 l1_2 l2_4 l4_6 l6_8 l8_9
private lemma o582 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 12→False:=k6 g 1 2 4 6 9 12 l1_2 l2_4 l4_6 l6_9 l9_12
private lemma o583 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=k6 g 1 2 4 6 9 14 l1_2 l2_4 l4_6 l6_9 l9_14
private lemma o584 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 9→F g 6 9 15→False:=k6 g 1 2 4 6 9 15 l1_2 l2_4 l4_6 l6_9 l9_15
private lemma o585 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=k6 g 1 2 4 6 11 12 l1_2 l2_4 l4_6 l6_11 l11_12
private lemma o586 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 12→F g 6 12 14→False:=k6 g 1 2 4 6 12 14 l1_2 l2_4 l4_6 l6_12 l12_14
private lemma o587 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 12→F g 6 12 15→False:=k6 g 1 2 4 6 12 15 l1_2 l2_4 l4_6 l6_12 l12_15
private lemma o588 (g:Ctx):F g 1 2 4→F g 2 4 7→F g 4 7 8→F g 7 8 9→False:=k6 g 1 2 4 7 8 9 l1_2 l2_4 l4_7 l7_8 l8_9
private lemma o589 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 1 2 4 9 11 12 l1_2 l2_4 l4_9 l9_11 l11_12
private lemma o590 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 1 2 4 9 11 14 l1_2 l2_4 l4_9 l9_11 l11_14
private lemma o591 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 1 2 4 9 14 15 l1_2 l2_4 l4_9 l9_14 l14_15
private lemma o592 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 1 2 5 6 9 12 l1_2 l2_5 l5_6 l6_9 l9_12
private lemma o593 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 1 2 5 6 9 14 l1_2 l2_5 l5_6 l6_9 l9_14
private lemma o594 (g:Ctx):F g 1 2 5→F g 2 5 8→F g 5 8 11→F g 8 11 12→False:=k6 g 1 2 5 8 11 12 l1_2 l2_5 l5_8 l8_11 l11_12
private lemma o595 (g:Ctx):F g 1 2 6→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 2 6 7 8 9 l1_2 l2_6 l6_7 l7_8 l8_9
private lemma o596 (g:Ctx):F g 1 2 6→F g 2 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 1 2 6 12 13 14 l1_2 l2_6 l6_12 l12_13 l13_14
private lemma o597 (g:Ctx):F g 1 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 1 2 9 11 12 14 l1_2 l2_9 l9_11 l11_12 l12_14
private lemma o598 (g:Ctx):F g 1 2 9→F g 2 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 2 9 11 13 14 l1_2 l2_9 l9_11 l11_13 l13_14
private lemma o599 (g:Ctx):F g 1 2 9→F g 2 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 2 9 12 13 14 l1_2 l2_9 l9_12 l12_13 l13_14
private lemma o600 (g:Ctx):F g 1 2 9→F g 2 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 1 2 9 12 14 15 l1_2 l2_9 l9_12 l12_14 l14_15
private lemma o601 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 9→F g 6 9 12→False:=k6 g 1 3 4 6 9 12 l1_3 l3_4 l4_6 l6_9 l9_12
private lemma o602 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 1 3 4 9 11 12 l1_3 l3_4 l4_9 l9_11 l11_12
private lemma o603 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 1 3 4 9 11 14 l1_3 l3_4 l4_9 l9_11 l11_14
private lemma o604 (g:Ctx):F g 1 3 6→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 3 6 7 8 9 l1_3 l3_6 l6_7 l7_8 l8_9
private lemma o605 (g:Ctx):F g 1 3 6→F g 3 6 8→F g 6 8 9→F g 8 9 14→False:=k6 g 1 3 6 8 9 14 l1_3 l3_6 l6_8 l8_9 l9_14
private lemma o606 (g:Ctx):F g 1 3 6→F g 3 6 8→F g 6 8 11→F g 8 11 12→False:=k6 g 1 3 6 8 11 12 l1_3 l3_6 l6_8 l8_11 l11_12
private lemma o607 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 1 3 9 11 12 14 l1_3 l3_9 l9_11 l11_12 l12_14
private lemma o608 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 1 3 9 11 12 15 l1_3 l3_9 l9_11 l11_12 l12_15
private lemma o609 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 3 9 11 13 14 l1_3 l3_9 l9_11 l11_13 l13_14
private lemma o610 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 1 3 9 11 14 15 l1_3 l3_9 l9_11 l11_14 l14_15
private lemma o611 (g:Ctx):F g 1 3 9→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 3 9 12 13 14 l1_3 l3_9 l9_12 l12_13 l13_14
private lemma o612 (g:Ctx):F g 1 3 12→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 3 12 13 14 15 l1_3 l3_12 l12_13 l13_14 l14_15
private lemma o613 (g:Ctx):F g 1 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 4 6 7 8 9 l1_4 l4_6 l6_7 l7_8 l8_9
private lemma o614 (g:Ctx):F g 1 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 12→False:=k6 g 1 4 6 7 8 12 l1_4 l4_6 l6_7 l7_8 l8_12
private lemma o615 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 1 4 9 11 12 14 l1_4 l4_9 l9_11 l11_12 l12_14
private lemma o616 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 1 4 9 11 12 15 l1_4 l4_9 l9_11 l11_12 l12_15
private lemma o617 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 4 9 11 13 14 l1_4 l4_9 l9_11 l11_13 l13_14
private lemma o618 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 1 4 9 11 14 15 l1_4 l4_9 l9_11 l11_14 l14_15
private lemma o619 (g:Ctx):F g 1 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 4 9 12 13 14 l1_4 l4_9 l9_12 l12_13 l13_14
private lemma o620 (g:Ctx):F g 1 4 9→F g 4 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 1 4 9 12 14 15 l1_4 l4_9 l9_12 l12_14 l14_15
private lemma o621 (g:Ctx):F g 1 4 11→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 4 11 12 13 14 l1_4 l4_11 l11_12 l12_13 l13_14
private lemma o622 (g:Ctx):F g 1 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 1 6 7 8 11 12 l1_6 l6_7 l7_8 l8_11 l11_12
private lemma o623 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 9 11 12 13 14 l1_9 l9_11 l11_12 l12_13 l13_14
private lemma o624 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 1 9 11 12 14 15 l1_9 l9_11 l11_12 l12_14 l14_15
private lemma o625 (g:Ctx):F g 1 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 1 9 11 13 14 15 l1_9 l9_11 l11_13 l13_14 l14_15
private lemma o626 (g:Ctx):F g 1 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 9 12 13 14 15 l1_9 l9_12 l12_13 l13_14 l14_15
private lemma o627 (g:Ctx):F g 2 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 2 3 9 11 13 14 l2_3 l3_9 l9_11 l11_13 l13_14
private lemma o628 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 2 4 5 6 9 12 l2_4 l4_5 l5_6 l6_9 l9_12
private lemma o629 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 13→False:=k6 g 2 4 5 6 9 13 l2_4 l4_5 l5_6 l6_9 l9_13
private lemma o630 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 2 4 5 6 9 14 l2_4 l4_5 l5_6 l6_9 l9_14
private lemma o631 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 15→False:=k6 g 2 4 5 6 9 15 l2_4 l4_5 l5_6 l6_9 l9_15
private lemma o632 (g:Ctx):F g 2 4 5→F g 4 5 8→F g 5 8 9→F g 8 9 14→False:=k6 g 2 4 5 8 9 14 l2_4 l4_5 l5_8 l8_9 l9_14
private lemma o633 (g:Ctx):F g 2 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 2 4 6 7 8 9 l2_4 l4_6 l6_7 l7_8 l8_9
private lemma o634 (g:Ctx):F g 2 4 6→F g 4 6 7→F g 6 7 10→F g 7 10 13→False:=k6 g 2 4 6 7 10 13 l2_4 l4_6 l6_7 l7_10 l10_13
private lemma o635 (g:Ctx):F g 2 4 6→F g 4 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 2 4 6 12 13 14 l2_4 l4_6 l6_12 l12_13 l13_14
private lemma o636 (g:Ctx):F g 2 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 13→False:=k6 g 2 4 9 11 12 13 l2_4 l4_9 l9_11 l11_12 l12_13
private lemma o637 (g:Ctx):F g 2 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 2 4 9 11 13 14 l2_4 l4_9 l9_11 l11_13 l13_14
private lemma o638 (g:Ctx):F g 2 5 6→F g 5 6 9→F g 6 9 12→F g 9 12 14→False:=k6 g 2 5 6 9 12 14 l2_5 l5_6 l6_9 l9_12 l12_14
private lemma o639 (g:Ctx):F g 2 5 6→F g 5 6 9→F g 6 9 12→F g 9 12 15→False:=k6 g 2 5 6 9 12 15 l2_5 l5_6 l6_9 l9_12 l12_15
private lemma o640 (g:Ctx):F g 2 5 6→F g 5 6 9→F g 6 9 14→F g 9 14 15→False:=k6 g 2 5 6 9 14 15 l2_5 l5_6 l6_9 l9_14 l14_15
private lemma o641 (g:Ctx):F g 2 5 6→F g 5 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 2 5 6 12 13 14 l2_5 l5_6 l6_12 l12_13 l13_14
private lemma o642 (g:Ctx):F g 2 5 8→F g 5 8 11→F g 8 11 12→F g 11 12 15→False:=k6 g 2 5 8 11 12 15 l2_5 l5_8 l8_11 l11_12 l12_15
private lemma o643 (g:Ctx):F g 2 5 8→F g 5 8 11→F g 8 11 13→F g 11 13 14→False:=k6 g 2 5 8 11 13 14 l2_5 l5_8 l8_11 l11_13 l13_14
private lemma o644 (g:Ctx):F g 2 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 2 6 7 8 11 12 l2_6 l6_7 l7_8 l8_11 l11_12
private lemma o645 (g:Ctx):F g 2 6 12→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 2 6 12 13 14 15 l2_6 l6_12 l12_13 l13_14 l14_15
private lemma o646 (g:Ctx):F g 2 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 2 9 11 12 13 14 l2_9 l9_11 l11_12 l12_13 l13_14
private lemma o647 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 3 4 5 6 9 12 l3_4 l4_5 l5_6 l6_9 l9_12
private lemma o648 (g:Ctx):F g 3 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 3 4 6 7 8 9 l3_4 l4_6 l6_7 l7_8 l8_9
private lemma o649 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 9→F g 8 9 12→False:=k6 g 3 4 6 8 9 12 l3_4 l4_6 l6_8 l8_9 l9_12
private lemma o650 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 9→F g 8 9 14→False:=k6 g 3 4 6 8 9 14 l3_4 l4_6 l6_8 l8_9 l9_14
private lemma o651 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 11→F g 8 11 12→False:=k6 g 3 4 6 8 11 12 l3_4 l4_6 l6_8 l8_11 l11_12
private lemma o652 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 11→F g 8 11 14→False:=k6 g 3 4 6 8 11 14 l3_4 l4_6 l6_8 l8_11 l11_14
private lemma o653 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 12→F g 8 12 14→False:=k6 g 3 4 6 8 12 14 l3_4 l4_6 l6_8 l8_12 l12_14
private lemma o654 (g:Ctx):F g 3 4 6→F g 4 6 11→F g 6 11 12→F g 11 12 14→False:=k6 g 3 4 6 11 12 14 l3_4 l4_6 l6_11 l11_12 l12_14
private lemma o655 (g:Ctx):F g 3 4 6→F g 4 6 11→F g 6 11 12→F g 11 12 15→False:=k6 g 3 4 6 11 12 15 l3_4 l4_6 l6_11 l11_12 l12_15
private lemma o656 (g:Ctx):F g 3 4 6→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 3 4 6 11 13 14 l3_4 l4_6 l6_11 l11_13 l13_14
private lemma o657 (g:Ctx):F g 3 4 6→F g 4 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 3 4 6 12 13 14 l3_4 l4_6 l6_12 l12_13 l13_14
private lemma o658 (g:Ctx):F g 3 4 8→F g 4 8 11→F g 8 11 13→F g 11 13 14→False:=k6 g 3 4 8 11 13 14 l3_4 l4_8 l8_11 l11_13 l13_14
private lemma o659 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 3 4 9 11 12 14 l3_4 l4_9 l9_11 l11_12 l12_14
private lemma o660 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 3 4 9 11 12 15 l3_4 l4_9 l9_11 l11_12 l12_15
private lemma o661 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 3 4 9 11 13 14 l3_4 l4_9 l9_11 l11_13 l13_14
private lemma o662 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 3 4 9 11 14 15 l3_4 l4_9 l9_11 l11_14 l14_15
private lemma o663 (g:Ctx):F g 3 4 9→F g 4 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 3 4 9 12 14 15 l3_4 l4_9 l9_12 l12_14 l14_15
private lemma o664 (g:Ctx):F g 3 6 7→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 3 6 7 8 9 14 l3_6 l6_7 l7_8 l8_9 l9_14
private lemma o665 (g:Ctx):F g 3 6 7→F g 6 7 8→F g 7 8 9→F g 8 9 15→False:=k6 g 3 6 7 8 9 15 l3_6 l6_7 l7_8 l8_9 l9_15
private lemma o666 (g:Ctx):F g 3 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 3 6 7 8 11 12 l3_6 l6_7 l7_8 l8_11 l11_12
private lemma o667 (g:Ctx):F g 3 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 14→False:=k6 g 3 6 7 8 11 14 l3_6 l6_7 l7_8 l8_11 l11_14
private lemma o668 (g:Ctx):F g 3 6 7→F g 6 7 8→F g 7 8 12→F g 8 12 14→False:=k6 g 3 6 7 8 12 14 l3_6 l6_7 l7_8 l8_12 l12_14
private lemma o669 (g:Ctx):F g 3 6 7→F g 6 7 12→F g 7 12 13→F g 12 13 14→False:=k6 g 3 6 7 12 13 14 l3_6 l6_7 l7_12 l12_13 l13_14
private lemma o670 (g:Ctx):F g 3 6 8→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=k6 g 3 6 8 12 13 14 l3_6 l6_8 l8_12 l12_13 l13_14
private lemma o671 (g:Ctx):F g 3 6 11→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 3 6 11 12 14 15 l3_6 l6_11 l11_12 l12_14 l14_15
private lemma o672 (g:Ctx):F g 3 6 11→F g 6 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 3 6 11 13 14 15 l3_6 l6_11 l11_13 l13_14 l14_15
private lemma o673 (g:Ctx):F g 3 6 12→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 6 12 13 14 15 l3_6 l6_12 l12_13 l13_14 l14_15
private lemma o674 (g:Ctx):F g 3 7 8→F g 7 8 11→F g 8 11 12→F g 11 12 13→False:=k6 g 3 7 8 11 12 13 l3_7 l7_8 l8_11 l11_12 l12_13
private lemma o675 (g:Ctx):F g 3 7 8→F g 7 8 12→F g 8 12 14→F g 12 14 15→False:=k6 g 3 7 8 12 14 15 l3_7 l7_8 l8_12 l12_14 l14_15
private lemma o676 (g:Ctx):F g 3 7 8→F g 7 8 13→F g 8 13 14→F g 13 14 15→False:=k6 g 3 7 8 13 14 15 l3_7 l7_8 l8_13 l13_14 l14_15
private lemma o677 (g:Ctx):F g 3 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 3 9 11 12 13 14 l3_9 l9_11 l11_12 l12_13 l13_14
private lemma o678 (g:Ctx):F g 3 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 3 9 11 12 14 15 l3_9 l9_11 l11_12 l12_14 l14_15
private lemma o679 (g:Ctx):F g 3 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 3 9 11 13 14 15 l3_9 l9_11 l11_13 l13_14 l14_15
private lemma o680 (g:Ctx):F g 3 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 9 12 13 14 15 l3_9 l9_12 l12_13 l13_14 l14_15
private lemma o681 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 4 6 7 8 9 14 l4_6 l6_7 l7_8 l8_9 l9_14
private lemma o682 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 4 6 7 8 11 12 l4_6 l6_7 l7_8 l8_11 l11_12
private lemma o683 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 12→F g 8 12 14→False:=k6 g 4 6 7 8 12 14 l4_6 l6_7 l7_8 l8_12 l12_14
private lemma o684 (g:Ctx):F g 4 6 8→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=k6 g 4 6 8 12 13 14 l4_6 l6_8 l8_12 l12_13 l13_14
private lemma o685 (g:Ctx):F g 4 6 12→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 6 12 13 14 15 l4_6 l6_12 l12_13 l13_14 l14_15
private lemma o686 (g:Ctx):F g 4 8 12→F g 8 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 8 12 13 14 15 l4_8 l8_12 l12_13 l13_14 l14_15
private lemma o687 (g:Ctx):F g 4 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 4 9 11 12 13 14 l4_9 l9_11 l11_12 l12_13 l13_14
private lemma o688 (g:Ctx):F g 4 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 4 9 11 12 14 15 l4_9 l9_11 l11_12 l12_14 l14_15
private lemma o689 (g:Ctx):F g 4 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 4 9 11 13 14 15 l4_9 l9_11 l11_13 l13_14 l14_15
private lemma o690 (g:Ctx):F g 4 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 9 12 13 14 15 l4_9 l9_12 l12_13 l13_14 l14_15
private lemma o691 (g:Ctx):F g 6 7 8→F g 7 8 9→F g 8 9 11→F g 9 11 12→False:=k6 g 6 7 8 9 11 12 l6_7 l7_8 l8_9 l9_11 l11_12
private lemma o692 (g:Ctx):F g 6 7 8→F g 7 8 9→F g 8 9 11→F g 9 11 13→False:=k6 g 6 7 8 9 11 13 l6_7 l7_8 l8_9 l9_11 l11_13
private lemma o693 (g:Ctx):F g 6 7 8→F g 7 8 9→F g 8 9 11→F g 9 11 14→False:=k6 g 6 7 8 9 11 14 l6_7 l7_8 l8_9 l9_11 l11_14
private lemma o694 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 12→F g 11 12 13→False:=k6 g 6 7 8 11 12 13 l6_7 l7_8 l8_11 l11_12 l12_13
private lemma o695 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 12→F g 11 12 14→False:=k6 g 6 7 8 11 12 14 l6_7 l7_8 l8_11 l11_12 l12_14
private lemma o696 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 12→F g 11 12 15→False:=k6 g 6 7 8 11 12 15 l6_7 l7_8 l8_11 l11_12 l12_15
private lemma o697 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 13→F g 11 13 14→False:=k6 g 6 7 8 11 13 14 l6_7 l7_8 l8_11 l11_13 l13_14
private lemma o698 (g:Ctx):F g 6 7 8→F g 7 8 11→F g 8 11 14→F g 11 14 15→False:=k6 g 6 7 8 11 14 15 l6_7 l7_8 l8_11 l11_14 l14_15
private lemma o699 (g:Ctx):F g 6 7 8→F g 7 8 12→F g 8 12 13→F g 12 13 14→False:=k6 g 6 7 8 12 13 14 l6_7 l7_8 l8_12 l12_13 l13_14
private lemma o700 (g:Ctx):F g 6 7 8→F g 7 8 12→F g 8 12 14→F g 12 14 15→False:=k6 g 6 7 8 12 14 15 l6_7 l7_8 l8_12 l12_14 l14_15
private lemma o701 (g:Ctx):F g 6 7 10→F g 7 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 6 7 10 12 13 14 l6_7 l7_10 l10_12 l12_13 l13_14
private lemma o702 (g:Ctx):F g 6 7 11→F g 7 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 6 7 11 12 13 14 l6_7 l7_11 l11_12 l12_13 l13_14
private lemma o703 (g:Ctx):F g 6 8 10→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 6 8 10 12 13 14 l6_8 l8_10 l10_12 l12_13 l13_14
private lemma o704 (g:Ctx):F g 6 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 6 11 12 13 14 15 l6_11 l11_12 l12_13 l13_14 l14_15
private lemma o705 (g:Ctx):F g 7 10 11→F g 10 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 7 10 11 12 13 14 l7_10 l10_11 l11_12 l12_13 l13_14
private lemma o706 (g:Ctx):F g 8 10 12→F g 10 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 8 10 12 13 14 15 l8_10 l10_12 l12_13 l13_14 l14_15
private lemma o707 (g:Ctx):F g 9 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 9 11 12 13 14 15 l9_11 l11_12 l12_13 l13_14 l14_15
private lemma o708 (g:Ctx):T g 0 1 3→T g 1 3 6→F g 0 2 4→F g 2 4 6→False:=j44 g 0 6 1 3 2 4 l0_1 l1_3 l3_6 l0_2 l2_4 l4_6
private lemma o709 (g:Ctx):T g 0 1 3→T g 1 3 6→F g 0 2 5→F g 2 5 6→False:=j44 g 0 6 1 3 2 5 l0_1 l1_3 l3_6 l0_2 l2_5 l5_6
private lemma o710 (g:Ctx):T g 0 1 4→T g 1 4 6→F g 0 2 3→F g 2 3 6→False:=j44 g 0 6 1 4 2 3 l0_1 l1_4 l4_6 l0_2 l2_3 l3_6
private lemma o711 (g:Ctx):T g 0 3 4→T g 3 4 6→F g 0 1 2→F g 1 2 6→False:=j44 g 0 6 3 4 1 2 l0_3 l3_4 l4_6 l0_1 l1_2 l2_6
private lemma o712 (g:Ctx):T g 0 1 2→T g 1 2 7→F g 0 4 5→F g 4 5 7→False:=j44 g 0 7 1 2 4 5 l0_1 l1_2 l2_7 l0_4 l4_5 l5_7
private lemma o713 (g:Ctx):T g 0 1 3→T g 1 3 7→F g 0 2 4→F g 2 4 7→False:=j44 g 0 7 1 3 2 4 l0_1 l1_3 l3_7 l0_2 l2_4 l4_7
private lemma o714 (g:Ctx):T g 0 1 3→T g 1 3 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 1 3 2 5 l0_1 l1_3 l3_7 l0_2 l2_5 l5_7
private lemma o715 (g:Ctx):T g 0 1 4→T g 1 4 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 1 4 2 3 l0_1 l1_4 l4_7 l0_2 l2_3 l3_7
private lemma o716 (g:Ctx):T g 0 1 4→T g 1 4 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 1 4 2 5 l0_1 l1_4 l4_7 l0_2 l2_5 l5_7
private lemma o717 (g:Ctx):T g 0 1 6→T g 1 6 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 1 6 2 3 l0_1 l1_6 l6_7 l0_2 l2_3 l3_7
private lemma o718 (g:Ctx):T g 0 2 3→T g 2 3 7→F g 0 4 5→F g 4 5 7→False:=j44 g 0 7 2 3 4 5 l0_2 l2_3 l3_7 l0_4 l4_5 l5_7
private lemma o719 (g:Ctx):T g 0 3 4→T g 3 4 7→F g 0 1 2→F g 1 2 7→False:=j44 g 0 7 3 4 1 2 l0_3 l3_4 l4_7 l0_1 l1_2 l2_7
private lemma o720 (g:Ctx):T g 0 3 6→T g 3 6 7→F g 0 1 2→F g 1 2 7→False:=j44 g 0 7 3 6 1 2 l0_3 l3_6 l6_7 l0_1 l1_2 l2_7
private lemma o721 (g:Ctx):T g 0 3 6→T g 3 6 7→F g 0 2 4→F g 2 4 7→False:=j44 g 0 7 3 6 2 4 l0_3 l3_6 l6_7 l0_2 l2_4 l4_7
private lemma o722 (g:Ctx):T g 0 3 6→T g 3 6 7→F g 0 2 5→F g 2 5 7→False:=j44 g 0 7 3 6 2 5 l0_3 l3_6 l6_7 l0_2 l2_5 l5_7
private lemma o723 (g:Ctx):T g 0 4 6→T g 4 6 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 4 6 2 3 l0_4 l4_6 l6_7 l0_2 l2_3 l3_7
private lemma o724 (g:Ctx):T g 0 1 3→T g 1 3 9→F g 0 5 6→F g 5 6 9→False:=j44 g 0 9 1 3 5 6 l0_1 l1_3 l3_9 l0_5 l5_6 l6_9
private lemma o725 (g:Ctx):T g 0 1 3→T g 1 3 9→F g 0 5 7→F g 5 7 9→False:=j44 g 0 9 1 3 5 7 l0_1 l1_3 l3_9 l0_5 l5_7 l7_9
private lemma o726 (g:Ctx):T g 0 1 4→T g 1 4 9→F g 0 5 6→F g 5 6 9→False:=j44 g 0 9 1 4 5 6 l0_1 l1_4 l4_9 l0_5 l5_6 l6_9
private lemma o727 (g:Ctx):T g 0 2 3→T g 2 3 9→F g 0 5 6→F g 5 6 9→False:=j44 g 0 9 2 3 5 6 l0_2 l2_3 l3_9 l0_5 l5_6 l6_9
private lemma o728 (g:Ctx):T g 0 2 3→T g 2 3 9→F g 0 5 7→F g 5 7 9→False:=j44 g 0 9 2 3 5 7 l0_2 l2_3 l3_9 l0_5 l5_7 l7_9
private lemma o729 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 4→F g 3 4 9→False:=j35 g 0 9 1 2 3 4 l0_1 l1_9 l0_2 l2_3 l3_4 l4_9
private lemma o730 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 6→F g 3 6 9→False:=j35 g 0 9 1 2 3 6 l0_1 l1_9 l0_2 l2_3 l3_6 l6_9
private lemma o731 (g:Ctx):T g 0 1 9→F g 0 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 0 9 1 2 5 6 l0_1 l1_9 l0_2 l2_5 l5_6 l6_9
private lemma o732 (g:Ctx):T g 0 1 9→F g 0 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 0 9 1 4 5 6 l0_1 l1_9 l0_4 l4_5 l5_6 l6_9
private lemma o733 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 4→F g 2 4 9→False:=j35 g 0 9 3 1 2 4 l0_3 l3_9 l0_1 l1_2 l2_4 l4_9
private lemma o734 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 6→F g 2 6 9→False:=j35 g 0 9 3 1 2 6 l0_3 l3_9 l0_1 l1_2 l2_6 l6_9
private lemma o735 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 7→F g 2 7 9→False:=j35 g 0 9 3 1 2 7 l0_3 l3_9 l0_1 l1_2 l2_7 l7_9
private lemma o736 (g:Ctx):T g 0 3 9→F g 0 1 5→F g 1 5 7→F g 5 7 9→False:=j35 g 0 9 3 1 5 7 l0_3 l3_9 l0_1 l1_5 l5_7 l7_9
private lemma o737 (g:Ctx):T g 0 3 9→F g 0 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 0 9 3 2 4 6 l0_3 l3_9 l0_2 l2_4 l4_6 l6_9
private lemma o738 (g:Ctx):T g 0 3 9→F g 0 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 0 9 3 2 5 6 l0_3 l3_9 l0_2 l2_5 l5_6 l6_9
private lemma o739 (g:Ctx):T g 0 4 9→F g 0 1 2→F g 1 2 3→F g 2 3 9→False:=j35 g 0 9 4 1 2 3 l0_4 l4_9 l0_1 l1_2 l2_3 l3_9
private lemma o740 (g:Ctx):T g 0 4 9→F g 0 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 0 9 4 2 5 6 l0_4 l4_9 l0_2 l2_5 l5_6 l6_9
private lemma o741 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 3→F g 2 3 11→False:=j35 g 0 11 9 1 2 3 l0_9 l9_11 l0_1 l1_2 l2_3 l3_11
private lemma o742 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 7→F g 2 7 11→False:=j35 g 0 11 9 1 2 7 l0_9 l9_11 l0_1 l1_2 l2_7 l7_11
private lemma o743 (g:Ctx):T g 0 9 11→F g 0 1 3→F g 1 3 6→F g 3 6 11→False:=j35 g 0 11 9 1 3 6 l0_9 l9_11 l0_1 l1_3 l3_6 l6_11
private lemma o744 (g:Ctx):T g 0 9 11→F g 0 1 4→F g 1 4 6→F g 4 6 11→False:=j35 g 0 11 9 1 4 6 l0_9 l9_11 l0_1 l1_4 l4_6 l6_11
private lemma o745 (g:Ctx):T g 0 9 11→F g 0 1 6→F g 1 6 8→F g 6 8 11→False:=j35 g 0 11 9 1 6 8 l0_9 l9_11 l0_1 l1_6 l6_8 l8_11
private lemma o746 (g:Ctx):T g 0 9 11→F g 0 2 5→F g 2 5 7→F g 5 7 11→False:=j35 g 0 11 9 2 5 7 l0_9 l9_11 l0_2 l2_5 l5_7 l7_11
private lemma o747 (g:Ctx):T g 0 9 11→F g 0 3 4→F g 3 4 6→F g 4 6 11→False:=j35 g 0 11 9 3 4 6 l0_9 l9_11 l0_3 l3_4 l4_6 l6_11
private lemma o748 (g:Ctx):T g 0 9 11→F g 0 3 4→F g 3 4 8→F g 4 8 11→False:=j35 g 0 11 9 3 4 8 l0_9 l9_11 l0_3 l3_4 l4_8 l8_11
private lemma o749 (g:Ctx):T g 0 9 11→F g 0 3 5→F g 3 5 8→F g 5 8 11→False:=j35 g 0 11 9 3 5 8 l0_9 l9_11 l0_3 l3_5 l5_8 l8_11
private lemma o750 (g:Ctx):T g 0 9 11→F g 0 3 6→F g 3 6 8→F g 6 8 11→False:=j35 g 0 11 9 3 6 8 l0_9 l9_11 l0_3 l3_6 l6_8 l8_11
private lemma o751 (g:Ctx):T g 0 9 11→F g 0 3 7→F g 3 7 8→F g 7 8 11→False:=j35 g 0 11 9 3 7 8 l0_9 l9_11 l0_3 l3_7 l7_8 l8_11
private lemma o752 (g:Ctx):T g 0 9 11→F g 0 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 0 11 9 4 6 8 l0_9 l9_11 l0_4 l4_6 l6_8 l8_11
private lemma o753 (g:Ctx):T g 0 1 12→F g 0 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 0 12 1 5 6 9 l0_1 l1_12 l0_5 l5_6 l6_9 l9_12
private lemma o754 (g:Ctx):T g 0 3 12→F g 0 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 0 12 3 5 6 9 l0_3 l3_12 l0_5 l5_6 l6_9 l9_12
private lemma o755 (g:Ctx):T g 0 9 12→F g 0 1 2→F g 1 2 3→F g 2 3 12→False:=j35 g 0 12 9 1 2 3 l0_9 l9_12 l0_1 l1_2 l2_3 l3_12
private lemma o756 (g:Ctx):T g 0 9 12→F g 0 1 3→F g 1 3 6→F g 3 6 12→False:=j35 g 0 12 9 1 3 6 l0_9 l9_12 l0_1 l1_3 l3_6 l6_12
private lemma o757 (g:Ctx):T g 0 9 12→F g 0 1 4→F g 1 4 6→F g 4 6 12→False:=j35 g 0 12 9 1 4 6 l0_9 l9_12 l0_1 l1_4 l4_6 l6_12
private lemma o758 (g:Ctx):T g 0 9 12→F g 0 2 3→F g 2 3 4→F g 3 4 12→False:=j35 g 0 12 9 2 3 4 l0_9 l9_12 l0_2 l2_3 l3_4 l4_12
private lemma o759 (g:Ctx):T g 0 9 12→F g 0 3 6→F g 3 6 11→F g 6 11 12→False:=j35 g 0 12 9 3 6 11 l0_9 l9_12 l0_3 l3_6 l6_11 l11_12
private lemma o760 (g:Ctx):T g 0 9 12→F g 0 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 0 12 9 4 6 11 l0_9 l9_12 l0_4 l4_6 l6_11 l11_12
private lemma o761 (g:Ctx):T g 1 2 4→T g 2 4 5→F g 1 2 3→F g 2 3 5→False:=j44 g 1 5 2 4 2 3 l1_2 l2_4 l4_5 l1_2 l2_3 l3_5
private lemma o762 (g:Ctx):T g 1 3 4→T g 3 4 6→F g 1 2 5→F g 2 5 6→False:=j44 g 1 6 3 4 2 5 l1_3 l3_4 l4_6 l1_2 l2_5 l5_6
private lemma o763 (g:Ctx):T g 1 3 4→T g 3 4 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 3 4 2 5 l1_3 l3_4 l4_7 l1_2 l2_5 l5_7
private lemma o764 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 2 4→F g 2 4 7→False:=j44 g 1 7 3 6 2 4 l1_3 l3_6 l6_7 l1_2 l2_4 l4_7
private lemma o765 (g:Ctx):T g 1 3 6→T g 3 6 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 3 6 2 5 l1_3 l3_6 l6_7 l1_2 l2_5 l5_7
private lemma o766 (g:Ctx):T g 1 4 6→T g 4 6 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 4 6 2 3 l1_4 l4_6 l6_7 l1_2 l2_3 l3_7
private lemma o767 (g:Ctx):T g 1 4 6→T g 4 6 7→F g 1 2 5→F g 2 5 7→False:=j44 g 1 7 4 6 2 5 l1_4 l4_6 l6_7 l1_2 l2_5 l5_7
private lemma o768 (g:Ctx):T g 1 3 4→T g 3 4 9→F g 1 2 6→F g 2 6 9→False:=j44 g 1 9 3 4 2 6 l1_3 l3_4 l4_9 l1_2 l2_6 l6_9
private lemma o769 (g:Ctx):T g 1 2 9→F g 1 2 3→F g 2 3 4→F g 3 4 9→False:=j35 g 1 9 2 2 3 4 l1_2 l2_9 l1_2 l2_3 l3_4 l4_9
private lemma o770 (g:Ctx):T g 1 3 9→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 1 9 3 2 4 6 l1_3 l3_9 l1_2 l2_4 l4_6 l6_9
private lemma o771 (g:Ctx):T g 1 3 9→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 1 9 3 2 5 6 l1_3 l3_9 l1_2 l2_5 l5_6 l6_9
private lemma o772 (g:Ctx):T g 1 3 9→F g 1 2 7→F g 2 7 8→F g 7 8 9→False:=j35 g 1 9 3 2 7 8 l1_3 l3_9 l1_2 l2_7 l7_8 l8_9
private lemma o773 (g:Ctx):T g 1 4 9→F g 1 2 3→F g 2 3 6→F g 3 6 9→False:=j35 g 1 9 4 2 3 6 l1_4 l4_9 l1_2 l2_3 l3_6 l6_9
private lemma o774 (g:Ctx):T g 1 4 9→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 1 9 4 2 5 6 l1_4 l4_9 l1_2 l2_5 l5_6 l6_9
private lemma o775 (g:Ctx):T g 1 3 7→T g 3 7 10→F g 1 2 4→F g 2 4 10→False:=j44 g 1 10 3 7 2 4 l1_3 l3_7 l7_10 l1_2 l2_4 l4_10
private lemma o776 (g:Ctx):T g 1 4 7→T g 4 7 10→F g 1 2 3→F g 2 3 10→False:=j44 g 1 10 4 7 2 3 l1_4 l4_7 l7_10 l1_2 l2_3 l3_10
private lemma o777 (g:Ctx):T g 1 6 7→T g 6 7 10→F g 1 2 4→F g 2 4 10→False:=j44 g 1 10 6 7 2 4 l1_6 l6_7 l7_10 l1_2 l2_4 l4_10
private lemma o778 (g:Ctx):T g 1 6 8→T g 6 8 10→F g 1 2 4→F g 2 4 10→False:=j44 g 1 10 6 8 2 4 l1_6 l6_8 l8_10 l1_2 l2_4 l4_10
private lemma o779 (g:Ctx):T g 1 2 6→T g 2 6 11→F g 1 5 8→F g 5 8 11→False:=j44 g 1 11 2 6 5 8 l1_2 l2_6 l6_11 l1_5 l5_8 l8_11
private lemma o780 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 4→F g 3 4 11→False:=j35 g 1 11 9 2 3 4 l1_9 l9_11 l1_2 l2_3 l3_4 l4_11
private lemma o781 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 6→F g 3 6 11→False:=j35 g 1 11 9 2 3 6 l1_9 l9_11 l1_2 l2_3 l3_6 l6_11
private lemma o782 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 7→F g 3 7 11→False:=j35 g 1 11 9 2 3 7 l1_9 l9_11 l1_2 l2_3 l3_7 l7_11
private lemma o783 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 8→F g 3 8 11→False:=j35 g 1 11 9 2 3 8 l1_9 l9_11 l1_2 l2_3 l3_8 l8_11
private lemma o784 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 10→F g 3 10 11→False:=j35 g 1 11 9 2 3 10 l1_9 l9_11 l1_2 l2_3 l3_10 l10_11
private lemma o785 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 6→F g 4 6 11→False:=j35 g 1 11 9 2 4 6 l1_9 l9_11 l1_2 l2_4 l4_6 l6_11
private lemma o786 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 7→F g 4 7 11→False:=j35 g 1 11 9 2 4 7 l1_9 l9_11 l1_2 l2_4 l4_7 l7_11
private lemma o787 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 8→F g 4 8 11→False:=j35 g 1 11 9 2 4 8 l1_9 l9_11 l1_2 l2_4 l4_8 l8_11
private lemma o788 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 10→F g 4 10 11→False:=j35 g 1 11 9 2 4 10 l1_9 l9_11 l1_2 l2_4 l4_10 l10_11
private lemma o789 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 7→F g 5 7 11→False:=j35 g 1 11 9 2 5 7 l1_9 l9_11 l1_2 l2_5 l5_7 l7_11
private lemma o790 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 8→F g 5 8 11→False:=j35 g 1 11 9 2 5 8 l1_9 l9_11 l1_2 l2_5 l5_8 l8_11
private lemma o791 (g:Ctx):T g 1 9 11→F g 1 2 6→F g 2 6 8→F g 6 8 11→False:=j35 g 1 11 9 2 6 8 l1_9 l9_11 l1_2 l2_6 l6_8 l8_11
private lemma o792 (g:Ctx):T g 1 9 11→F g 1 2 7→F g 2 7 8→F g 7 8 11→False:=j35 g 1 11 9 2 7 8 l1_9 l9_11 l1_2 l2_7 l7_8 l8_11
private lemma o793 (g:Ctx):T g 1 9 11→F g 1 2 7→F g 2 7 10→F g 7 10 11→False:=j35 g 1 11 9 2 7 10 l1_9 l9_11 l1_2 l2_7 l7_10 l10_11
private lemma o794 (g:Ctx):T g 1 9 11→F g 1 3 4→F g 3 4 6→F g 4 6 11→False:=j35 g 1 11 9 3 4 6 l1_9 l9_11 l1_3 l3_4 l4_6 l6_11
private lemma o795 (g:Ctx):T g 1 9 11→F g 1 3 4→F g 3 4 8→F g 4 8 11→False:=j35 g 1 11 9 3 4 8 l1_9 l9_11 l1_3 l3_4 l4_8 l8_11
private lemma o796 (g:Ctx):T g 1 9 11→F g 1 3 6→F g 3 6 8→F g 6 8 11→False:=j35 g 1 11 9 3 6 8 l1_9 l9_11 l1_3 l3_6 l6_8 l8_11
private lemma o797 (g:Ctx):T g 1 9 11→F g 1 3 7→F g 3 7 8→F g 7 8 11→False:=j35 g 1 11 9 3 7 8 l1_9 l9_11 l1_3 l3_7 l7_8 l8_11
private lemma o798 (g:Ctx):T g 1 9 11→F g 1 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 1 11 9 4 5 8 l1_9 l9_11 l1_4 l4_5 l5_8 l8_11
private lemma o799 (g:Ctx):T g 1 9 11→F g 1 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 1 11 9 4 6 8 l1_9 l9_11 l1_4 l4_6 l6_8 l8_11
private lemma o800 (g:Ctx):T g 1 9 11→F g 1 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 1 11 9 4 7 8 l1_9 l9_11 l1_4 l4_7 l7_8 l8_11
private lemma o801 (g:Ctx):T g 1 9 11→F g 1 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 1 11 9 6 7 8 l1_9 l9_11 l1_6 l6_7 l7_8 l8_11
private lemma o802 (g:Ctx):T g 1 3 12→F g 1 2 4→F g 2 4 6→F g 4 6 12→False:=j35 g 1 12 3 2 4 6 l1_3 l3_12 l1_2 l2_4 l4_6 l6_12
private lemma o803 (g:Ctx):T g 1 3 12→F g 1 2 6→F g 2 6 9→F g 6 9 12→False:=j35 g 1 12 3 2 6 9 l1_3 l3_12 l1_2 l2_6 l6_9 l9_12
private lemma o804 (g:Ctx):T g 1 3 12→F g 1 2 6→F g 2 6 11→F g 6 11 12→False:=j35 g 1 12 3 2 6 11 l1_3 l3_12 l1_2 l2_6 l6_11 l11_12
private lemma o805 (g:Ctx):T g 1 3 12→F g 1 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 1 12 3 5 6 9 l1_3 l3_12 l1_5 l5_6 l6_9 l9_12
private lemma o806 (g:Ctx):T g 1 4 12→F g 1 2 6→F g 2 6 11→F g 6 11 12→False:=j35 g 1 12 4 2 6 11 l1_4 l4_12 l1_2 l2_6 l6_11 l11_12
private lemma o807 (g:Ctx):T g 1 9 12→F g 1 2 3→F g 2 3 4→F g 3 4 12→False:=j35 g 1 12 9 2 3 4 l1_9 l9_12 l1_2 l2_3 l3_4 l4_12
private lemma o808 (g:Ctx):T g 1 9 12→F g 1 2 3→F g 2 3 6→F g 3 6 12→False:=j35 g 1 12 9 2 3 6 l1_9 l9_12 l1_2 l2_3 l3_6 l6_12
private lemma o809 (g:Ctx):T g 1 9 12→F g 1 2 4→F g 2 4 6→F g 4 6 12→False:=j35 g 1 12 9 2 4 6 l1_9 l9_12 l1_2 l2_4 l4_6 l6_12
private lemma o810 (g:Ctx):T g 1 9 12→F g 1 2 4→F g 2 4 7→F g 4 7 12→False:=j35 g 1 12 9 2 4 7 l1_9 l9_12 l1_2 l2_4 l4_7 l7_12
private lemma o811 (g:Ctx):T g 1 9 12→F g 1 2 4→F g 2 4 11→F g 4 11 12→False:=j35 g 1 12 9 2 4 11 l1_9 l9_12 l1_2 l2_4 l4_11 l11_12
private lemma o812 (g:Ctx):T g 1 9 12→F g 1 2 6→F g 2 6 11→F g 6 11 12→False:=j35 g 1 12 9 2 6 11 l1_9 l9_12 l1_2 l2_6 l6_11 l11_12
private lemma o813 (g:Ctx):T g 1 9 12→F g 1 2 7→F g 2 7 11→F g 7 11 12→False:=j35 g 1 12 9 2 7 11 l1_9 l9_12 l1_2 l2_7 l7_11 l11_12
private lemma o814 (g:Ctx):T g 1 9 12→F g 1 3 4→F g 3 4 6→F g 4 6 12→False:=j35 g 1 12 9 3 4 6 l1_9 l9_12 l1_3 l3_4 l4_6 l6_12
private lemma o815 (g:Ctx):T g 1 9 12→F g 1 3 7→F g 3 7 8→F g 7 8 12→False:=j35 g 1 12 9 3 7 8 l1_9 l9_12 l1_3 l3_7 l7_8 l8_12
private lemma o816 (g:Ctx):T g 1 9 12→F g 1 3 9→F g 3 9 11→F g 9 11 12→False:=j35 g 1 12 9 3 9 11 l1_9 l9_12 l1_3 l3_9 l9_11 l11_12
private lemma o817 (g:Ctx):T g 1 9 12→F g 1 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 1 12 9 4 6 11 l1_9 l9_12 l1_4 l4_6 l6_11 l11_12
private lemma o818 (g:Ctx):T g 1 9 12→F g 1 4 7→F g 4 7 8→F g 7 8 12→False:=j35 g 1 12 9 4 7 8 l1_9 l9_12 l1_4 l4_7 l7_8 l8_12
private lemma o819 (g:Ctx):T g 1 9 12→F g 1 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 1 12 9 5 6 9 l1_9 l9_12 l1_5 l5_6 l6_9 l9_12
private lemma o820 (g:Ctx):T g 1 12 13→F g 1 5 6→F g 5 6 9→F g 6 9 13→False:=j35 g 1 13 12 5 6 9 l1_12 l12_13 l1_5 l5_6 l6_9 l9_13
private lemma o821 (g:Ctx):T g 2 3 6→T g 3 6 7→F g 2 4 5→F g 4 5 7→False:=j44 g 2 7 3 6 4 5 l2_3 l3_6 l6_7 l2_4 l4_5 l5_7
private lemma o822 (g:Ctx):T g 2 5 8→F g 2 3 6→F g 3 6 7→F g 6 7 8→False:=j35 g 2 8 5 3 6 7 l2_5 l5_8 l2_3 l3_6 l6_7 l7_8
private lemma o823 (g:Ctx):T g 2 3 4→T g 3 4 9→F g 2 5 6→F g 5 6 9→False:=j44 g 2 9 3 4 5 6 l2_3 l3_4 l4_9 l2_5 l5_6 l6_9
private lemma o824 (g:Ctx):T g 2 3 5→T g 3 5 9→F g 2 5 6→F g 5 6 9→False:=j44 g 2 9 3 5 5 6 l2_3 l3_5 l5_9 l2_5 l5_6 l6_9
private lemma o825 (g:Ctx):T g 2 4 5→T g 4 5 9→F g 2 5 6→F g 5 6 9→False:=j44 g 2 9 4 5 5 6 l2_4 l4_5 l5_9 l2_5 l5_6 l6_9
private lemma o826 (g:Ctx):T g 2 3 9→F g 2 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 2 9 3 4 5 6 l2_3 l3_9 l2_4 l4_5 l5_6 l6_9
private lemma o827 (g:Ctx):T g 2 3 9→F g 2 4 5→F g 4 5 7→F g 5 7 9→False:=j35 g 2 9 3 4 5 7 l2_3 l3_9 l2_4 l4_5 l5_7 l7_9
private lemma o828 (g:Ctx):T g 2 3 9→F g 2 4 6→F g 4 6 8→F g 6 8 9→False:=j35 g 2 9 3 4 6 8 l2_3 l3_9 l2_4 l4_6 l6_8 l8_9
private lemma o829 (g:Ctx):T g 2 3 9→F g 2 4 7→F g 4 7 8→F g 7 8 9→False:=j35 g 2 9 3 4 7 8 l2_3 l3_9 l2_4 l4_7 l7_8 l8_9
private lemma o830 (g:Ctx):T g 2 3 9→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 2 9 3 6 7 8 l2_3 l3_9 l2_6 l6_7 l7_8 l8_9
private lemma o831 (g:Ctx):T g 2 4 9→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 2 9 4 6 7 8 l2_4 l4_9 l2_6 l6_7 l7_8 l8_9
private lemma o832 (g:Ctx):T g 2 6 7→T g 6 7 10→F g 2 4 5→F g 4 5 10→False:=j44 g 2 10 6 7 4 5 l2_6 l6_7 l7_10 l2_4 l4_5 l5_10
private lemma o833 (g:Ctx):T g 2 6 7→T g 6 7 10→F g 2 4 6→F g 4 6 10→False:=j44 g 2 10 6 7 4 6 l2_6 l6_7 l7_10 l2_4 l4_6 l6_10
private lemma o834 (g:Ctx):T g 2 7 8→T g 7 8 10→F g 2 4 5→F g 4 5 10→False:=j44 g 2 10 7 8 4 5 l2_7 l7_8 l8_10 l2_4 l4_5 l5_10
private lemma o835 (g:Ctx):T g 2 7 8→T g 7 8 10→F g 2 4 7→F g 4 7 10→False:=j44 g 2 10 7 8 4 7 l2_7 l7_8 l8_10 l2_4 l4_7 l7_10
private lemma o836 (g:Ctx):T g 2 3 4→T g 3 4 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 4 5 8 l2_3 l3_4 l4_11 l2_5 l5_8 l8_11
private lemma o837 (g:Ctx):T g 2 3 5→T g 3 5 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 5 5 8 l2_3 l3_5 l5_11 l2_5 l5_8 l8_11
private lemma o838 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 6 5 8 l2_3 l3_6 l6_11 l2_5 l5_8 l8_11
private lemma o839 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 6 7 8 l2_3 l3_6 l6_11 l2_7 l7_8 l8_11
private lemma o840 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 4 8→F g 4 8 11→False:=j44 g 2 11 3 9 4 8 l2_3 l3_9 l9_11 l2_4 l4_8 l8_11
private lemma o841 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 3 9 5 8 l2_3 l3_9 l9_11 l2_5 l5_8 l8_11
private lemma o842 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 6 8→F g 6 8 11→False:=j44 g 2 11 3 9 6 8 l2_3 l3_9 l9_11 l2_6 l6_8 l8_11
private lemma o843 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 9 7 8 l2_3 l3_9 l9_11 l2_7 l7_8 l8_11
private lemma o844 (g:Ctx):T g 2 4 5→T g 4 5 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 5 5 8 l2_4 l4_5 l5_11 l2_5 l5_8 l8_11
private lemma o845 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 6 5 8 l2_4 l4_6 l6_11 l2_5 l5_8 l8_11
private lemma o846 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 6 7 8 l2_4 l4_6 l6_11 l2_7 l7_8 l8_11
private lemma o847 (g:Ctx):T g 2 4 7→T g 4 7 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 7 7 8 l2_4 l4_7 l7_11 l2_7 l7_8 l8_11
private lemma o848 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 4 9 5 8 l2_4 l4_9 l9_11 l2_5 l5_8 l8_11
private lemma o849 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 9 7 8 l2_4 l4_9 l9_11 l2_7 l7_8 l8_11
private lemma o850 (g:Ctx):T g 2 6 9→T g 6 9 11→F g 2 5 8→F g 5 8 11→False:=j44 g 2 11 6 9 5 8 l2_6 l6_9 l9_11 l2_5 l5_8 l8_11
private lemma o851 (g:Ctx):T g 2 6 11→F g 2 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 2 11 6 4 5 7 l2_6 l6_11 l2_4 l4_5 l5_7 l7_11
private lemma o852 (g:Ctx):T g 2 9 11→F g 2 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 2 11 9 4 5 7 l2_9 l9_11 l2_4 l4_5 l5_7 l7_11
private lemma o853 (g:Ctx):T g 2 9 11→F g 2 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 2 11 9 4 5 8 l2_9 l9_11 l2_4 l4_5 l5_8 l8_11
private lemma o854 (g:Ctx):T g 2 9 11→F g 2 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 2 11 9 4 6 8 l2_9 l9_11 l2_4 l4_6 l6_8 l8_11
private lemma o855 (g:Ctx):T g 2 9 11→F g 2 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 2 11 9 6 7 8 l2_9 l9_11 l2_6 l6_7 l7_8 l8_11
private lemma o856 (g:Ctx):T g 2 3 6→T g 3 6 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 3 6 5 8 l2_3 l3_6 l6_12 l2_5 l5_8 l8_12
private lemma o857 (g:Ctx):T g 2 3 9→T g 3 9 12→F g 2 7 8→F g 7 8 12→False:=j44 g 2 12 3 9 7 8 l2_3 l3_9 l9_12 l2_7 l7_8 l8_12
private lemma o858 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 3 11 5 8 l2_3 l3_11 l11_12 l2_5 l5_8 l8_12
private lemma o859 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 7 8→F g 7 8 12→False:=j44 g 2 12 3 11 7 8 l2_3 l3_11 l11_12 l2_7 l7_8 l8_12
private lemma o860 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 7 10→F g 7 10 12→False:=j44 g 2 12 3 11 7 10 l2_3 l3_11 l11_12 l2_7 l7_10 l10_12
private lemma o861 (g:Ctx):T g 2 4 6→T g 4 6 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 4 6 5 10 l2_4 l4_6 l6_12 l2_5 l5_10 l10_12
private lemma o862 (g:Ctx):T g 2 6 7→T g 6 7 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 6 7 5 10 l2_6 l6_7 l7_12 l2_5 l5_10 l10_12
private lemma o863 (g:Ctx):T g 2 6 8→T g 6 8 12→F g 2 4 10→F g 4 10 12→False:=j44 g 2 12 6 8 4 10 l2_6 l6_8 l8_12 l2_4 l4_10 l10_12
private lemma o864 (g:Ctx):T g 2 6 8→T g 6 8 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 6 8 5 10 l2_6 l6_8 l8_12 l2_5 l5_10 l10_12
private lemma o865 (g:Ctx):T g 2 7 8→T g 7 8 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 7 8 5 10 l2_7 l7_8 l8_12 l2_5 l5_10 l10_12
private lemma o866 (g:Ctx):T g 2 3 12→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 2 12 3 4 6 11 l2_3 l3_12 l2_4 l4_6 l6_11 l11_12
private lemma o867 (g:Ctx):T g 2 3 12→F g 2 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 2 12 3 5 6 9 l2_3 l3_12 l2_5 l5_6 l6_9 l9_12
private lemma o868 (g:Ctx):T g 2 3 12→F g 2 5 8→F g 5 8 11→F g 8 11 12→False:=j35 g 2 12 3 5 8 11 l2_3 l3_12 l2_5 l5_8 l8_11 l11_12
private lemma o869 (g:Ctx):T g 2 3 12→F g 2 6 7→F g 6 7 10→F g 7 10 12→False:=j35 g 2 12 3 6 7 10 l2_3 l3_12 l2_6 l6_7 l7_10 l10_12
private lemma o870 (g:Ctx):T g 2 9 12→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 2 12 9 4 6 11 l2_9 l9_12 l2_4 l4_6 l6_11 l11_12
private lemma o871 (g:Ctx):T g 2 9 12→F g 2 4 7→F g 4 7 10→F g 7 10 12→False:=j35 g 2 12 9 4 7 10 l2_9 l9_12 l2_4 l4_7 l7_10 l10_12
private lemma o872 (g:Ctx):T g 2 3 12→T g 3 12 13→F g 2 7 8→F g 7 8 13→False:=j44 g 2 13 3 12 7 8 l2_3 l3_12 l12_13 l2_7 l7_8 l8_13
private lemma o873 (g:Ctx):T g 2 4 6→T g 4 6 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 4 6 5 10 l2_4 l4_6 l6_13 l2_5 l5_10 l10_13
private lemma o874 (g:Ctx):T g 2 4 11→T g 4 11 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 4 11 5 10 l2_4 l4_11 l11_13 l2_5 l5_10 l10_13
private lemma o875 (g:Ctx):T g 2 6 7→T g 6 7 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 6 7 4 10 l2_6 l6_7 l7_13 l2_4 l4_10 l10_13
private lemma o876 (g:Ctx):T g 2 6 11→T g 6 11 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 6 11 5 10 l2_6 l6_11 l11_13 l2_5 l5_10 l10_13
private lemma o877 (g:Ctx):T g 2 7 8→T g 7 8 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 7 8 4 10 l2_7 l7_8 l8_13 l2_4 l4_10 l10_13
private lemma o878 (g:Ctx):T g 2 7 8→T g 7 8 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 7 8 5 10 l2_7 l7_8 l8_13 l2_5 l5_10 l10_13
private lemma o879 (g:Ctx):T g 2 7 11→T g 7 11 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 7 11 4 10 l2_7 l7_11 l11_13 l2_4 l4_10 l10_13
private lemma o880 (g:Ctx):T g 2 3 14→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=j35 g 2 14 3 4 6 9 l2_3 l3_14 l2_4 l4_6 l6_9 l9_14
private lemma o881 (g:Ctx):T g 2 3 14→F g 2 4 8→F g 4 8 9→F g 8 9 14→False:=j35 g 2 14 3 4 8 9 l2_3 l3_14 l2_4 l4_8 l8_9 l9_14
private lemma o882 (g:Ctx):T g 2 3 14→F g 2 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 2 14 3 5 6 9 l2_3 l3_14 l2_5 l5_6 l6_9 l9_14
private lemma o883 (g:Ctx):T g 2 3 14→F g 2 5 8→F g 5 8 9→F g 8 9 14→False:=j35 g 2 14 3 5 8 9 l2_3 l3_14 l2_5 l5_8 l8_9 l9_14
private lemma o884 (g:Ctx):T g 2 3 14→F g 2 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 2 14 3 6 11 13 l2_3 l3_14 l2_6 l6_11 l11_13 l13_14
private lemma o885 (g:Ctx):T g 2 3 14→F g 2 7 8→F g 7 8 12→F g 8 12 14→False:=j35 g 2 14 3 7 8 12 l2_3 l3_14 l2_7 l7_8 l8_12 l12_14
private lemma o886 (g:Ctx):T g 3 4 9→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 3 9 4 6 7 8 l3_4 l4_9 l3_6 l6_7 l7_8 l8_9
private lemma o887 (g:Ctx):T g 3 4 6→T g 4 6 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 6 5 8 l3_4 l4_6 l6_11 l3_5 l5_8 l8_11
private lemma o888 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 9 5 8 l3_4 l4_9 l9_11 l3_5 l5_8 l8_11
private lemma o889 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 6 8→F g 6 8 11→False:=j44 g 3 11 4 9 6 8 l3_4 l4_9 l9_11 l3_6 l6_8 l8_11
private lemma o890 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 9 7 8 l3_4 l4_9 l9_11 l3_7 l7_8 l8_11
private lemma o891 (g:Ctx):T g 3 4 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 4 6 7 8 l3_4 l4_11 l3_6 l6_7 l7_8 l8_11
private lemma o892 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 7→F g 5 7 11→False:=j35 g 3 11 9 4 5 7 l3_9 l9_11 l3_4 l4_5 l5_7 l7_11
private lemma o893 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 3 11 9 4 5 8 l3_9 l9_11 l3_4 l4_5 l5_8 l8_11
private lemma o894 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 10→F g 5 10 11→False:=j35 g 3 11 9 4 5 10 l3_9 l9_11 l3_4 l4_5 l5_10 l10_11
private lemma o895 (g:Ctx):T g 3 9 11→F g 3 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 3 11 9 4 6 8 l3_9 l9_11 l3_4 l4_6 l6_8 l8_11
private lemma o896 (g:Ctx):T g 3 9 11→F g 3 4 6→F g 4 6 10→F g 6 10 11→False:=j35 g 3 11 9 4 6 10 l3_9 l9_11 l3_4 l4_6 l6_10 l10_11
private lemma o897 (g:Ctx):T g 3 9 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 9 4 7 8 l3_9 l9_11 l3_4 l4_7 l7_8 l8_11
private lemma o898 (g:Ctx):T g 3 9 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 9 6 7 8 l3_9 l9_11 l3_6 l6_7 l7_8 l8_11
private lemma o899 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 4 9 7 8 l3_4 l4_9 l9_12 l3_7 l7_8 l8_12
private lemma o900 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 4 11 5 10 l3_4 l4_11 l11_12 l3_5 l5_10 l10_12
private lemma o901 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 4 11 7 8 l3_4 l4_11 l11_12 l3_7 l7_8 l8_12
private lemma o902 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 7 10→F g 7 10 12→False:=j44 g 3 12 4 11 7 10 l3_4 l4_11 l11_12 l3_7 l7_10 l10_12
private lemma o903 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 8 10→F g 8 10 12→False:=j44 g 3 12 4 11 8 10 l3_4 l4_11 l11_12 l3_8 l8_10 l10_12
private lemma o904 (g:Ctx):T g 3 6 8→T g 6 8 12→F g 3 4 5→F g 4 5 12→False:=j44 g 3 12 6 8 4 5 l3_6 l6_8 l8_12 l3_4 l4_5 l5_12
private lemma o905 (g:Ctx):T g 3 6 8→T g 6 8 12→F g 3 4 10→F g 4 10 12→False:=j44 g 3 12 6 8 4 10 l3_6 l6_8 l8_12 l3_4 l4_10 l10_12
private lemma o906 (g:Ctx):T g 3 6 8→T g 6 8 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 6 8 5 10 l3_6 l6_8 l8_12 l3_5 l5_10 l10_12
private lemma o907 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 4 5→F g 4 5 12→False:=j44 g 3 12 6 11 4 5 l3_6 l6_11 l11_12 l3_4 l4_5 l5_12
private lemma o908 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 4 8→F g 4 8 12→False:=j44 g 3 12 6 11 4 8 l3_6 l6_11 l11_12 l3_4 l4_8 l8_12
private lemma o909 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 4 10→F g 4 10 12→False:=j44 g 3 12 6 11 4 10 l3_6 l6_11 l11_12 l3_4 l4_10 l10_12
private lemma o910 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 5 8→F g 5 8 12→False:=j44 g 3 12 6 11 5 8 l3_6 l6_11 l11_12 l3_5 l5_8 l8_12
private lemma o911 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 6 11 5 10 l3_6 l6_11 l11_12 l3_5 l5_10 l10_12
private lemma o912 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 6 11 7 8 l3_6 l6_11 l11_12 l3_7 l7_8 l8_12
private lemma o913 (g:Ctx):T g 3 6 11→T g 6 11 12→F g 3 7 10→F g 7 10 12→False:=j44 g 3 12 6 11 7 10 l3_6 l6_11 l11_12 l3_7 l7_10 l10_12
private lemma o914 (g:Ctx):T g 3 7 11→T g 7 11 12→F g 3 4 5→F g 4 5 12→False:=j44 g 3 12 7 11 4 5 l3_7 l7_11 l11_12 l3_4 l4_5 l5_12
private lemma o915 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 4 10→F g 4 10 12→False:=j44 g 3 12 9 11 4 10 l3_9 l9_11 l11_12 l3_4 l4_10 l10_12
private lemma o916 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 9 11 5 10 l3_9 l9_11 l11_12 l3_5 l5_10 l10_12
private lemma o917 (g:Ctx):T g 3 4 12→F g 3 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 3 12 4 5 6 9 l3_4 l4_12 l3_5 l5_6 l6_9 l9_12
private lemma o918 (g:Ctx):T g 3 4 12→F g 3 5 8→F g 5 8 11→F g 8 11 12→False:=j35 g 3 12 4 5 8 11 l3_4 l4_12 l3_5 l5_8 l8_11 l11_12
private lemma o919 (g:Ctx):T g 3 9 12→F g 3 4 6→F g 4 6 9→F g 6 9 12→False:=j35 g 3 12 9 4 6 9 l3_9 l9_12 l3_4 l4_6 l6_9 l9_12
private lemma o920 (g:Ctx):T g 3 9 12→F g 3 4 6→F g 4 6 11→F g 6 11 12→False:=j35 g 3 12 9 4 6 11 l3_9 l9_12 l3_4 l4_6 l6_11 l11_12
private lemma o921 (g:Ctx):T g 3 9 12→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 3 12 9 4 9 11 l3_9 l9_12 l3_4 l4_9 l9_11 l11_12
private lemma o922 (g:Ctx):T g 3 9 12→F g 3 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 3 12 9 5 6 9 l3_9 l9_12 l3_5 l5_6 l6_9 l9_12
private lemma o923 (g:Ctx):T g 3 9 12→F g 3 6 7→F g 6 7 8→F g 7 8 12→False:=j35 g 3 12 9 6 7 8 l3_9 l9_12 l3_6 l6_7 l7_8 l8_12
private lemma o924 (g:Ctx):T g 3 4 12→T g 4 12 13→F g 3 7 8→F g 7 8 13→False:=j44 g 3 13 4 12 7 8 l3_4 l4_12 l12_13 l3_7 l7_8 l8_13
private lemma o925 (g:Ctx):T g 3 6 11→T g 6 11 13→F g 3 5 10→F g 5 10 13→False:=j44 g 3 13 6 11 5 10 l3_6 l6_11 l11_13 l3_5 l5_10 l10_13
private lemma o926 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 4 8→F g 4 8 13→False:=j44 g 3 13 6 12 4 8 l3_6 l6_12 l12_13 l3_4 l4_8 l8_13
private lemma o927 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 5 8→F g 5 8 13→False:=j44 g 3 13 6 12 5 8 l3_6 l6_12 l12_13 l3_5 l5_8 l8_13
private lemma o928 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 7 10→F g 7 10 13→False:=j44 g 3 13 6 12 7 10 l3_6 l6_12 l12_13 l3_7 l7_10 l10_13
private lemma o929 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 8 10→F g 8 10 13→False:=j44 g 3 13 6 12 8 10 l3_6 l6_12 l12_13 l3_8 l8_10 l10_13
private lemma o930 (g:Ctx):T g 3 7 11→T g 7 11 13→F g 3 4 10→F g 4 10 13→False:=j44 g 3 13 7 11 4 10 l3_7 l7_11 l11_13 l3_4 l4_10 l10_13
private lemma o931 (g:Ctx):T g 3 9 11→T g 9 11 13→F g 3 4 10→F g 4 10 13→False:=j44 g 3 13 9 11 4 10 l3_9 l9_11 l11_13 l3_4 l4_10 l10_13
private lemma o932 (g:Ctx):T g 3 9 11→T g 9 11 13→F g 3 5 10→F g 5 10 13→False:=j44 g 3 13 9 11 5 10 l3_9 l9_11 l11_13 l3_5 l5_10 l10_13
private lemma o933 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 4 10→F g 4 10 13→False:=j44 g 3 13 9 12 4 10 l3_9 l9_12 l12_13 l3_4 l4_10 l10_13
private lemma o934 (g:Ctx):T g 3 11 12→T g 11 12 13→F g 3 7 8→F g 7 8 13→False:=j44 g 3 13 11 12 7 8 l3_11 l11_12 l12_13 l3_7 l7_8 l8_13
private lemma o935 (g:Ctx):T g 3 9 13→F g 3 4 5→F g 4 5 7→F g 5 7 13→False:=j35 g 3 13 9 4 5 7 l3_9 l9_13 l3_4 l4_5 l5_7 l7_13
private lemma o936 (g:Ctx):T g 3 9 13→F g 3 4 5→F g 4 5 10→F g 5 10 13→False:=j35 g 3 13 9 4 5 10 l3_9 l9_13 l3_4 l4_5 l5_10 l10_13
private lemma o937 (g:Ctx):T g 3 9 13→F g 3 5 6→F g 5 6 9→F g 6 9 13→False:=j35 g 3 13 9 5 6 9 l3_9 l9_13 l3_5 l5_6 l6_9 l9_13
private lemma o938 (g:Ctx):T g 3 12 13→F g 3 4 6→F g 4 6 11→F g 6 11 13→False:=j35 g 3 13 12 4 6 11 l3_12 l12_13 l3_4 l4_6 l6_11 l11_13
private lemma o939 (g:Ctx):T g 3 12 13→F g 3 4 9→F g 4 9 11→F g 9 11 13→False:=j35 g 3 13 12 4 9 11 l3_12 l12_13 l3_4 l4_9 l9_11 l11_13
private lemma o940 (g:Ctx):T g 3 12 13→F g 3 5 6→F g 5 6 9→F g 6 9 13→False:=j35 g 3 13 12 5 6 9 l3_12 l12_13 l3_5 l5_6 l6_9 l9_13
private lemma o941 (g:Ctx):T g 3 12 13→F g 3 5 8→F g 5 8 11→F g 8 11 13→False:=j35 g 3 13 12 5 8 11 l3_12 l12_13 l3_5 l5_8 l8_11 l11_13
private lemma o942 (g:Ctx):T g 3 12 13→F g 3 6 7→F g 6 7 8→F g 7 8 13→False:=j35 g 3 13 12 6 7 8 l3_12 l12_13 l3_6 l6_7 l7_8 l8_13
private lemma o943 (g:Ctx):T g 3 12 13→F g 3 6 7→F g 6 7 10→F g 7 10 13→False:=j35 g 3 13 12 6 7 10 l3_12 l12_13 l3_6 l6_7 l7_10 l10_13
private lemma o944 (g:Ctx):T g 3 4 14→F g 3 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 3 14 4 5 6 9 l3_4 l4_14 l3_5 l5_6 l6_9 l9_14
private lemma o945 (g:Ctx):T g 3 4 14→F g 3 5 8→F g 5 8 9→F g 8 9 14→False:=j35 g 3 14 4 5 8 9 l3_4 l4_14 l3_5 l5_8 l8_9 l9_14
private lemma o946 (g:Ctx):T g 3 4 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 4 6 11 13 l3_4 l4_14 l3_6 l6_11 l11_13 l13_14
private lemma o947 (g:Ctx):T g 3 4 14→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=j35 g 3 14 4 9 11 12 l3_4 l4_14 l3_9 l9_11 l11_12 l12_14
private lemma o948 (g:Ctx):T g 3 4 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 4 9 11 13 l3_4 l4_14 l3_9 l9_11 l11_13 l13_14
private lemma o949 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 9→F g 6 9 14→False:=j35 g 3 14 9 4 6 9 l3_9 l9_14 l3_4 l4_6 l6_9 l9_14
private lemma o950 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 12→F g 6 12 14→False:=j35 g 3 14 9 4 6 12 l3_9 l9_14 l3_4 l4_6 l6_12 l12_14
private lemma o951 (g:Ctx):T g 3 9 14→F g 3 4 6→F g 4 6 13→F g 6 13 14→False:=j35 g 3 14 9 4 6 13 l3_9 l9_14 l3_4 l4_6 l6_13 l13_14
private lemma o952 (g:Ctx):T g 3 9 14→F g 3 4 8→F g 4 8 9→F g 8 9 14→False:=j35 g 3 14 9 4 8 9 l3_9 l9_14 l3_4 l4_8 l8_9 l9_14
private lemma o953 (g:Ctx):T g 3 9 14→F g 3 4 11→F g 4 11 13→F g 11 13 14→False:=j35 g 3 14 9 4 11 13 l3_9 l9_14 l3_4 l4_11 l11_13 l13_14
private lemma o954 (g:Ctx):T g 3 9 14→F g 3 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 3 14 9 5 6 9 l3_9 l9_14 l3_5 l5_6 l6_9 l9_14
private lemma o955 (g:Ctx):T g 3 9 14→F g 3 5 8→F g 5 8 9→F g 8 9 14→False:=j35 g 3 14 9 5 8 9 l3_9 l9_14 l3_5 l5_8 l8_9 l9_14
private lemma o956 (g:Ctx):T g 3 9 14→F g 3 5 12→F g 5 12 13→F g 12 13 14→False:=j35 g 3 14 9 5 12 13 l3_9 l9_14 l3_5 l5_12 l12_13 l13_14
private lemma o957 (g:Ctx):T g 3 9 14→F g 3 6 8→F g 6 8 13→F g 8 13 14→False:=j35 g 3 14 9 6 8 13 l3_9 l9_14 l3_6 l6_8 l8_13 l13_14
private lemma o958 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 3 14 9 6 11 12 l3_9 l9_14 l3_6 l6_11 l11_12 l12_14
private lemma o959 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 9 6 11 13 l3_9 l9_14 l3_6 l6_11 l11_13 l13_14
private lemma o960 (g:Ctx):T g 3 9 14→F g 3 6 12→F g 6 12 13→F g 12 13 14→False:=j35 g 3 14 9 6 12 13 l3_9 l9_14 l3_6 l6_12 l12_13 l13_14
private lemma o961 (g:Ctx):T g 3 9 14→F g 3 7 8→F g 7 8 12→F g 8 12 14→False:=j35 g 3 14 9 7 8 12 l3_9 l9_14 l3_7 l7_8 l8_12 l12_14
private lemma o962 (g:Ctx):T g 3 9 14→F g 3 7 8→F g 7 8 13→F g 8 13 14→False:=j35 g 3 14 9 7 8 13 l3_9 l9_14 l3_7 l7_8 l8_13 l13_14
private lemma o963 (g:Ctx):T g 3 9 14→F g 3 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 3 14 9 11 12 13 l3_9 l9_14 l3_11 l11_12 l12_13 l13_14
private lemma o964 (g:Ctx):T g 3 12 14→F g 3 4 6→F g 4 6 13→F g 6 13 14→False:=j35 g 3 14 12 4 6 13 l3_12 l12_14 l3_4 l4_6 l6_13 l13_14
private lemma o965 (g:Ctx):T g 3 12 14→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=j35 g 3 14 12 4 9 11 l3_12 l12_14 l3_4 l4_9 l9_11 l11_14
private lemma o966 (g:Ctx):T g 3 12 14→F g 3 5 8→F g 5 8 11→F g 8 11 14→False:=j35 g 3 14 12 5 8 11 l3_12 l12_14 l3_5 l5_8 l8_11 l11_14
private lemma o967 (g:Ctx):T g 3 12 14→F g 3 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 3 14 12 7 8 11 l3_12 l12_14 l3_7 l7_8 l8_11 l11_14
private lemma o968 (g:Ctx):T g 3 12 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 12 9 11 13 l3_12 l12_14 l3_9 l9_11 l11_13 l13_14
private lemma o969 (g:Ctx):T g 3 9 15→F g 3 5 8→F g 5 8 9→F g 8 9 15→False:=j35 g 3 15 9 5 8 9 l3_9 l9_15 l3_5 l5_8 l8_9 l9_15
private lemma o970 (g:Ctx):T g 3 9 15→F g 3 6 11→F g 6 11 12→F g 11 12 15→False:=j35 g 3 15 9 6 11 12 l3_9 l9_15 l3_6 l6_11 l11_12 l12_15
private lemma o971 (g:Ctx):T g 3 9 15→F g 3 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 3 15 9 11 12 14 l3_9 l9_15 l3_11 l11_12 l12_14 l14_15
private lemma o972 (g:Ctx):T g 3 9 15→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 3 15 9 12 13 14 l3_9 l9_15 l3_12 l12_13 l13_14 l14_15
private lemma o973 (g:Ctx):T g 3 12 15→F g 3 5 6→F g 5 6 9→F g 6 9 15→False:=j35 g 3 15 12 5 6 9 l3_12 l12_15 l3_5 l5_6 l6_9 l9_15
private lemma o974 (g:Ctx):T g 3 12 15→F g 3 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 3 15 12 9 11 13 l3_12 l12_15 l3_9 l9_11 l11_13 l13_15
private lemma o975 (g:Ctx):T g 3 12 15→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=j35 g 3 15 12 9 11 14 l3_12 l12_15 l3_9 l9_11 l11_14 l14_15
private lemma o976 (g:Ctx):T g 3 12 15→F g 3 9 13→F g 9 13 14→F g 13 14 15→False:=j35 g 3 15 12 9 13 14 l3_12 l12_15 l3_9 l9_13 l13_14 l14_15
private lemma o977 (g:Ctx):T g 3 12 15→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 3 15 12 12 13 14 l3_12 l12_15 l3_12 l12_13 l13_14 l14_15
private lemma o978 (g:Ctx):T g 3 14 15→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=j35 g 3 15 14 9 11 12 l3_14 l14_15 l3_9 l9_11 l11_12 l12_15
private lemma o979 (g:Ctx):T g 3 14 15→F g 3 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 3 15 14 9 11 13 l3_14 l14_15 l3_9 l9_11 l11_13 l13_15
private lemma o980 (g:Ctx):T g 3 14 15→F g 3 9 12→F g 9 12 13→F g 12 13 15→False:=j35 g 3 15 14 9 12 13 l3_14 l14_15 l3_9 l9_12 l12_13 l13_15
private lemma o981 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 6 9 7 8 l4_6 l6_9 l9_11 l4_7 l7_8 l8_11
private lemma o982 (g:Ctx):T g 4 6 11→F g 4 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 4 11 6 6 7 8 l4_6 l6_11 l4_6 l6_7 l7_8 l8_11
private lemma o983 (g:Ctx):T g 4 9 11→F g 4 5 8→F g 5 8 10→F g 8 10 11→False:=j35 g 4 11 9 5 8 10 l4_9 l9_11 l4_5 l5_8 l8_10 l10_11
private lemma o984 (g:Ctx):T g 4 9 11→F g 4 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 4 11 9 6 7 8 l4_9 l9_11 l4_6 l6_7 l7_8 l8_11
private lemma o985 (g:Ctx):T g 4 6 8→T g 6 8 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 6 8 5 10 l4_6 l6_8 l8_12 l4_5 l5_10 l10_12
private lemma o986 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 6 11 5 10 l4_6 l6_11 l11_12 l4_5 l5_10 l10_12
private lemma o987 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 7 8→F g 7 8 12→False:=j44 g 4 12 6 11 7 8 l4_6 l6_11 l11_12 l4_7 l7_8 l8_12
private lemma o988 (g:Ctx):T g 4 6 11→T g 6 11 12→F g 4 7 10→F g 7 10 12→False:=j44 g 4 12 6 11 7 10 l4_6 l6_11 l11_12 l4_7 l7_10 l10_12
private lemma o989 (g:Ctx):T g 4 7 8→T g 7 8 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 7 8 5 10 l4_7 l7_8 l8_12 l4_5 l5_10 l10_12
private lemma o990 (g:Ctx):T g 4 7 11→T g 7 11 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 7 11 5 10 l4_7 l7_11 l11_12 l4_5 l5_10 l10_12
private lemma o991 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 5 10→F g 5 10 12→False:=j44 g 4 12 9 11 5 10 l4_9 l9_11 l11_12 l4_5 l5_10 l10_12
private lemma o992 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 7 10→F g 7 10 12→False:=j44 g 4 12 9 11 7 10 l4_9 l9_11 l11_12 l4_7 l7_10 l10_12
private lemma o993 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 8 10→F g 8 10 12→False:=j44 g 4 12 9 11 8 10 l4_9 l9_11 l11_12 l4_8 l8_10 l10_12
private lemma o994 (g:Ctx):T g 4 9 12→F g 4 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 4 12 9 5 6 9 l4_9 l9_12 l4_5 l5_6 l6_9 l9_12
private lemma o995 (g:Ctx):T g 4 9 12→F g 4 5 8→F g 5 8 11→F g 8 11 12→False:=j35 g 4 12 9 5 8 11 l4_9 l9_12 l4_5 l5_8 l8_11 l11_12
private lemma o996 (g:Ctx):T g 4 9 12→F g 4 6 7→F g 6 7 8→F g 7 8 12→False:=j35 g 4 12 9 6 7 8 l4_9 l9_12 l4_6 l6_7 l7_8 l8_12
private lemma o997 (g:Ctx):T g 4 6 8→T g 6 8 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 8 5 10 l4_6 l6_8 l8_13 l4_5 l5_10 l10_13
private lemma o998 (g:Ctx):T g 4 6 11→T g 6 11 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 11 5 10 l4_6 l6_11 l11_13 l4_5 l5_10 l10_13
private lemma o999 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 5 8→F g 5 8 13→False:=j44 g 4 13 6 12 5 8 l4_6 l6_12 l12_13 l4_5 l5_8 l8_13
private lemma o1000 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 12 5 10 l4_6 l6_12 l12_13 l4_5 l5_10 l10_13
private lemma o1001 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 7 8→F g 7 8 13→False:=j44 g 4 13 6 12 7 8 l4_6 l6_12 l12_13 l4_7 l7_8 l8_13
private lemma o1002 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 7 10→F g 7 10 13→False:=j44 g 4 13 6 12 7 10 l4_6 l6_12 l12_13 l4_7 l7_10 l10_13
private lemma o1003 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 8 10→F g 8 10 13→False:=j44 g 4 13 6 12 8 10 l4_6 l6_12 l12_13 l4_8 l8_10 l10_13
private lemma o1004 (g:Ctx):T g 4 7 8→T g 7 8 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 7 8 5 10 l4_7 l7_8 l8_13 l4_5 l5_10 l10_13
private lemma o1005 (g:Ctx):T g 4 7 11→T g 7 11 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 7 11 5 10 l4_7 l7_11 l11_13 l4_5 l5_10 l10_13
private lemma o1006 (g:Ctx):T g 4 8 11→T g 8 11 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 8 11 5 10 l4_8 l8_11 l11_13 l4_5 l5_10 l10_13
private lemma o1007 (g:Ctx):T g 4 9 11→T g 9 11 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 9 11 5 10 l4_9 l9_11 l11_13 l4_5 l5_10 l10_13
private lemma o1008 (g:Ctx):T g 4 9 11→T g 9 11 13→F g 4 8 10→F g 8 10 13→False:=j44 g 4 13 9 11 8 10 l4_9 l9_11 l11_13 l4_8 l8_10 l10_13
private lemma o1009 (g:Ctx):T g 4 11 12→T g 11 12 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 11 12 5 10 l4_11 l11_12 l12_13 l4_5 l5_10 l10_13
private lemma o1010 (g:Ctx):T g 4 7 11→T g 7 11 14→F g 4 10 13→F g 10 13 14→False:=j44 g 4 14 7 11 10 13 l4_7 l7_11 l11_14 l4_10 l10_13 l13_14
private lemma o1011 (g:Ctx):T g 4 9 14→F g 4 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 4 14 9 5 6 9 l4_9 l9_14 l4_5 l5_6 l6_9 l9_14
private lemma o1012 (g:Ctx):T g 4 9 14→F g 4 5 8→F g 5 8 9→F g 8 9 14→False:=j35 g 4 14 9 5 8 9 l4_9 l9_14 l4_5 l5_8 l8_9 l9_14
private lemma o1013 (g:Ctx):T g 4 9 14→F g 4 5 12→F g 5 12 13→F g 12 13 14→False:=j35 g 4 14 9 5 12 13 l4_9 l9_14 l4_5 l5_12 l12_13 l13_14
private lemma o1014 (g:Ctx):T g 4 9 14→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 4 14 9 6 11 13 l4_9 l9_14 l4_6 l6_11 l11_13 l13_14
private lemma o1015 (g:Ctx):T g 4 9 14→F g 4 7 8→F g 7 8 9→F g 8 9 14→False:=j35 g 4 14 9 7 8 9 l4_9 l9_14 l4_7 l7_8 l8_9 l9_14
private lemma o1016 (g:Ctx):T g 4 9 14→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 4 14 9 11 12 13 l4_9 l9_14 l4_11 l11_12 l12_13 l13_14
private lemma o1017 (g:Ctx):T g 4 12 14→F g 4 5 8→F g 5 8 11→F g 8 11 14→False:=j35 g 4 14 12 5 8 11 l4_12 l12_14 l4_5 l5_8 l8_11 l11_14
private lemma o1018 (g:Ctx):T g 4 12 14→F g 4 6 8→F g 6 8 11→F g 8 11 14→False:=j35 g 4 14 12 6 8 11 l4_12 l12_14 l4_6 l6_8 l8_11 l11_14
private lemma o1019 (g:Ctx):T g 4 12 14→F g 4 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 4 14 12 7 8 11 l4_12 l12_14 l4_7 l7_8 l8_11 l11_14
private lemma o1020 (g:Ctx):T g 4 12 14→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 4 14 12 9 11 13 l4_12 l12_14 l4_9 l9_11 l11_13 l13_14
private lemma o1021 (g:Ctx):T g 4 6 11→T g 6 11 15→F g 4 11 12→F g 11 12 15→False:=j44 g 4 15 6 11 11 12 l4_6 l6_11 l11_15 l4_11 l11_12 l12_15
private lemma o1022 (g:Ctx):T g 4 9 15→F g 4 5 8→F g 5 8 9→F g 8 9 15→False:=j35 g 4 15 9 5 8 9 l4_9 l9_15 l4_5 l5_8 l8_9 l9_15
private lemma o1023 (g:Ctx):T g 4 9 15→F g 4 6 11→F g 6 11 12→F g 11 12 15→False:=j35 g 4 15 9 6 11 12 l4_9 l9_15 l4_6 l6_11 l11_12 l12_15
private lemma o1024 (g:Ctx):T g 4 9 15→F g 4 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 4 15 9 11 12 14 l4_9 l9_15 l4_11 l11_12 l12_14 l14_15
private lemma o1025 (g:Ctx):T g 4 9 15→F g 4 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 4 15 9 12 13 14 l4_9 l9_15 l4_12 l12_13 l13_14 l14_15
private lemma o1026 (g:Ctx):T g 4 12 15→F g 4 5 8→F g 5 8 9→F g 8 9 15→False:=j35 g 4 15 12 5 8 9 l4_12 l12_15 l4_5 l5_8 l8_9 l9_15
private lemma o1027 (g:Ctx):T g 4 12 15→F g 4 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 4 15 12 9 11 13 l4_12 l12_15 l4_9 l9_11 l11_13 l13_15
private lemma o1028 (g:Ctx):T g 4 12 15→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=j35 g 4 15 12 9 11 14 l4_12 l12_15 l4_9 l9_11 l11_14 l14_15
private lemma o1029 (g:Ctx):T g 4 12 15→F g 4 9 13→F g 9 13 14→F g 13 14 15→False:=j35 g 4 15 12 9 13 14 l4_12 l12_15 l4_9 l9_13 l13_14 l14_15
private lemma o1030 (g:Ctx):T g 4 14 15→F g 4 5 8→F g 5 8 11→F g 8 11 15→False:=j35 g 4 15 14 5 8 11 l4_14 l14_15 l4_5 l5_8 l8_11 l11_15
private lemma o1031 (g:Ctx):T g 4 14 15→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=j35 g 4 15 14 9 11 12 l4_14 l14_15 l4_9 l9_11 l11_12 l12_15
private lemma o1032 (g:Ctx):T g 4 14 15→F g 4 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 4 15 14 9 11 13 l4_14 l14_15 l4_9 l9_11 l11_13 l13_15
private lemma o1033 (g:Ctx):T g 4 14 15→F g 4 9 12→F g 9 12 13→F g 12 13 15→False:=j35 g 4 15 14 9 12 13 l4_14 l14_15 l4_9 l9_12 l12_13 l13_15
private lemma o1034 (g:Ctx):T g 5 7 11→T g 7 11 14→F g 5 10 13→F g 10 13 14→False:=j44 g 5 14 7 11 10 13 l5_7 l7_11 l11_14 l5_10 l10_13 l13_14
private lemma o1035 (g:Ctx):T g 5 8 11→T g 8 11 14→F g 5 6 9→F g 6 9 14→False:=j44 g 5 14 8 11 6 9 l5_8 l8_11 l11_14 l5_6 l6_9 l9_14
private lemma o1036 (g:Ctx):T g 5 8 11→T g 8 11 14→F g 5 11 13→F g 11 13 14→False:=j44 g 5 14 8 11 11 13 l5_8 l8_11 l11_14 l5_11 l11_13 l13_14
private lemma o1037 (g:Ctx):T g 5 8 11→T g 8 11 14→F g 5 12 13→F g 12 13 14→False:=j44 g 5 14 8 11 12 13 l5_8 l8_11 l11_14 l5_12 l12_13 l13_14
private lemma o1038 (g:Ctx):T g 6 9 11→F g 6 7 8→F g 7 8 9→F g 8 9 11→False:=j35 g 6 11 9 7 8 9 l6_9 l9_11 l6_7 l7_8 l8_9 l9_11
private lemma o1039 (g:Ctx):T g 6 8 11→T g 8 11 12→F g 6 7 8→F g 7 8 12→False:=j44 g 6 12 8 11 7 8 l6_8 l8_11 l11_12 l6_7 l7_8 l8_12
private lemma o1040 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 7 8→F g 7 8 12→False:=j44 g 6 12 9 11 7 8 l6_9 l9_11 l11_12 l6_7 l7_8 l8_12
private lemma o1041 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 7 10→F g 7 10 12→False:=j44 g 6 12 9 11 7 10 l6_9 l9_11 l11_12 l6_7 l7_10 l10_12
private lemma o1042 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 8 10→F g 8 10 12→False:=j44 g 6 12 9 11 8 10 l6_9 l9_11 l11_12 l6_8 l8_10 l10_12
private lemma o1043 (g:Ctx):T g 6 9 12→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 6 12 9 7 8 11 l6_9 l9_12 l6_7 l7_8 l8_11 l11_12
private lemma o1044 (g:Ctx):T g 6 9 12→F g 6 7 10→F g 7 10 11→F g 10 11 12→False:=j35 g 6 12 9 7 10 11 l6_9 l9_12 l6_7 l7_10 l10_11 l11_12
private lemma o1045 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 9 11 7 8 l6_9 l9_11 l11_13 l6_7 l7_8 l8_13
private lemma o1046 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 9 11 7 10 l6_9 l9_11 l11_13 l6_7 l7_10 l10_13
private lemma o1047 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 8 10→F g 8 10 13→False:=j44 g 6 13 9 11 8 10 l6_9 l9_11 l11_13 l6_8 l8_10 l10_13
private lemma o1048 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 9 12 7 8 l6_9 l9_12 l12_13 l6_7 l7_8 l8_13
private lemma o1049 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 9 12 7 10 l6_9 l9_12 l12_13 l6_7 l7_10 l10_13
private lemma o1050 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 11 12 7 8 l6_11 l11_12 l12_13 l6_7 l7_8 l8_13
private lemma o1051 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 11 12 7 10 l6_11 l11_12 l12_13 l6_7 l7_10 l10_13
private lemma o1052 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 8 10→F g 8 10 13→False:=j44 g 6 13 11 12 8 10 l6_11 l11_12 l12_13 l6_8 l8_10 l10_13
private lemma o1053 (g:Ctx):T g 6 9 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 9 7 8 11 l6_9 l9_13 l6_7 l7_8 l8_11 l11_13
private lemma o1054 (g:Ctx):T g 6 11 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 11 7 8 11 l6_11 l11_13 l6_7 l7_8 l8_11 l11_13
private lemma o1055 (g:Ctx):T g 6 12 13→F g 6 7 8→F g 7 8 9→F g 8 9 13→False:=j35 g 6 13 12 7 8 9 l6_12 l12_13 l6_7 l7_8 l8_9 l9_13
private lemma o1056 (g:Ctx):T g 6 12 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 12 7 8 11 l6_12 l12_13 l6_7 l7_8 l8_11 l11_13
private lemma o1057 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 7 13→F g 7 13 14→False:=j44 g 6 14 9 11 7 13 l6_9 l9_11 l11_14 l6_7 l7_13 l13_14
private lemma o1058 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 8 10→F g 8 10 14→False:=j44 g 6 14 9 11 8 10 l6_9 l9_11 l11_14 l6_8 l8_10 l10_14
private lemma o1059 (g:Ctx):T g 6 9 12→T g 9 12 14→F g 6 7 13→F g 7 13 14→False:=j44 g 6 14 9 12 7 13 l6_9 l9_12 l12_14 l6_7 l7_13 l13_14
private lemma o1060 (g:Ctx):T g 6 9 13→T g 9 13 14→F g 6 7 10→F g 7 10 14→False:=j44 g 6 14 9 13 7 10 l6_9 l9_13 l13_14 l6_7 l7_10 l10_14
private lemma o1061 (g:Ctx):T g 6 11 13→T g 11 13 14→F g 6 7 10→F g 7 10 14→False:=j44 g 6 14 11 13 7 10 l6_11 l11_13 l13_14 l6_7 l7_10 l10_14
private lemma o1062 (g:Ctx):T g 6 11 13→T g 11 13 14→F g 6 8 10→F g 8 10 14→False:=j44 g 6 14 11 13 8 10 l6_11 l11_13 l13_14 l6_8 l8_10 l10_14
private lemma o1063 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=j35 g 6 14 9 7 8 9 l6_9 l9_14 l6_7 l7_8 l8_9 l9_14
private lemma o1064 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 6 14 9 7 8 11 l6_9 l9_14 l6_7 l7_8 l8_11 l11_14
private lemma o1065 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 12→F g 8 12 14→False:=j35 g 6 14 9 7 8 12 l6_9 l9_14 l6_7 l7_8 l8_12 l12_14
private lemma o1066 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 13→F g 8 13 14→False:=j35 g 6 14 9 7 8 13 l6_9 l9_14 l6_7 l7_8 l8_13 l13_14
private lemma o1067 (g:Ctx):T g 6 9 14→F g 6 7 10→F g 7 10 13→F g 10 13 14→False:=j35 g 6 14 9 7 10 13 l6_9 l9_14 l6_7 l7_10 l10_13 l13_14
private lemma o1068 (g:Ctx):T g 6 9 14→F g 6 7 11→F g 7 11 12→F g 11 12 14→False:=j35 g 6 14 9 7 11 12 l6_9 l9_14 l6_7 l7_11 l11_12 l12_14
private lemma o1069 (g:Ctx):T g 6 9 14→F g 6 7 11→F g 7 11 13→F g 11 13 14→False:=j35 g 6 14 9 7 11 13 l6_9 l9_14 l6_7 l7_11 l11_13 l13_14
private lemma o1070 (g:Ctx):T g 6 9 14→F g 6 7 12→F g 7 12 13→F g 12 13 14→False:=j35 g 6 14 9 7 12 13 l6_9 l9_14 l6_7 l7_12 l12_13 l13_14
private lemma o1071 (g:Ctx):T g 6 9 14→F g 6 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 6 14 9 8 10 13 l6_9 l9_14 l6_8 l8_10 l10_13 l13_14
private lemma o1072 (g:Ctx):T g 6 9 14→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 6 14 9 8 12 13 l6_9 l9_14 l6_8 l8_12 l12_13 l13_14
private lemma o1073 (g:Ctx):T g 6 9 14→F g 6 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 6 14 9 11 12 13 l6_9 l9_14 l6_11 l11_12 l12_13 l13_14
private lemma o1074 (g:Ctx):T g 6 12 14→F g 6 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 6 14 12 8 10 13 l6_12 l12_14 l6_8 l8_10 l10_13 l13_14
private lemma o1075 (g:Ctx):T g 6 9 12→T g 9 12 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 9 12 8 10 l6_9 l9_12 l12_15 l6_8 l8_10 l10_15
private lemma o1076 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 9 14 8 10 l6_9 l9_14 l14_15 l6_8 l8_10 l10_15
private lemma o1077 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 12 13→F g 12 13 15→False:=j44 g 6 15 9 14 12 13 l6_9 l9_14 l14_15 l6_12 l12_13 l13_15
private lemma o1078 (g:Ctx):T g 6 11 13→T g 11 13 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 11 13 8 10 l6_11 l11_13 l13_15 l6_8 l8_10 l10_15
private lemma o1079 (g:Ctx):T g 6 12 13→T g 12 13 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 12 13 8 10 l6_12 l12_13 l13_15 l6_8 l8_10 l10_15
private lemma o1080 (g:Ctx):T g 6 12 14→T g 12 14 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 12 14 8 10 l6_12 l12_14 l14_15 l6_8 l8_10 l10_15
private lemma o1081 (g:Ctx):T g 6 13 14→T g 13 14 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 13 14 8 10 l6_13 l13_14 l14_15 l6_8 l8_10 l10_15
private lemma o1082 (g:Ctx):T g 6 9 15→F g 6 7 8→F g 7 8 9→F g 8 9 15→False:=j35 g 6 15 9 7 8 9 l6_9 l9_15 l6_7 l7_8 l8_9 l9_15
private lemma o1083 (g:Ctx):T g 6 9 15→F g 6 7 8→F g 7 8 13→F g 8 13 15→False:=j35 g 6 15 9 7 8 13 l6_9 l9_15 l6_7 l7_8 l8_13 l13_15
private lemma o1084 (g:Ctx):T g 6 9 15→F g 6 7 11→F g 7 11 12→F g 11 12 15→False:=j35 g 6 15 9 7 11 12 l6_9 l9_15 l6_7 l7_11 l11_12 l12_15
private lemma o1085 (g:Ctx):T g 6 9 15→F g 6 7 11→F g 7 11 14→F g 11 14 15→False:=j35 g 6 15 9 7 11 14 l6_9 l9_15 l6_7 l7_11 l11_14 l14_15
private lemma o1086 (g:Ctx):T g 6 9 15→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 6 15 9 11 12 14 l6_9 l9_15 l6_11 l11_12 l12_14 l14_15
private lemma o1087 (g:Ctx):T g 6 9 15→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 6 15 9 12 13 14 l6_9 l9_15 l6_12 l12_13 l13_14 l14_15
private lemma o1088 (g:Ctx):T g 7 9 14→F g 7 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 7 14 9 10 12 13 l7_9 l9_14 l7_10 l10_12 l12_13 l13_14
private lemma o1089 (g:Ctx):T g 8 9 11→T g 9 11 13→F g 8 10 12→F g 10 12 13→False:=j44 g 8 13 9 11 10 12 l8_9 l9_11 l11_13 l8_10 l10_12 l12_13
private lemma o1090 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 9 11 10 13 l8_9 l9_11 l11_14 l8_10 l10_13 l13_14
private lemma o1091 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 12 13→F g 12 13 14→False:=j44 g 8 14 9 11 12 13 l8_9 l9_11 l11_14 l8_12 l12_13 l13_14
private lemma o1092 (g:Ctx):T g 8 9 12→T g 9 12 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 9 12 10 13 l8_9 l9_12 l12_14 l8_10 l10_13 l13_14
private lemma o1093 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 11 12 10 13 l8_11 l11_12 l12_14 l8_10 l10_13 l13_14
private lemma o1094 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 12 13→F g 12 13 14→False:=j44 g 8 14 11 12 12 13 l8_11 l11_12 l12_14 l8_12 l12_13 l13_14
private lemma o1095 (g:Ctx):T g 8 9 14→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 8 14 9 10 12 13 l8_9 l9_14 l8_10 l10_12 l12_13 l13_14
private lemma o1096 (g:Ctx):T g 8 9 12→T g 9 12 15→F g 8 10 14→F g 10 14 15→False:=j44 g 8 15 9 12 10 14 l8_9 l9_12 l12_15 l8_10 l10_14 l14_15
private lemma o1097 (g:Ctx):T g 8 9 12→T g 9 12 15→F g 8 13 14→F g 13 14 15→False:=j44 g 8 15 9 12 13 14 l8_9 l9_12 l12_15 l8_13 l13_14 l14_15
private lemma o1098 (g:Ctx):T g 8 9 14→T g 9 14 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 9 14 10 13 l8_9 l9_14 l14_15 l8_10 l10_13 l13_15
private lemma o1099 (g:Ctx):T g 8 11 12→T g 11 12 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 11 12 10 13 l8_11 l11_12 l12_15 l8_10 l10_13 l13_15
private lemma o1100 (g:Ctx):T g 8 11 12→T g 11 12 15→F g 8 13 14→F g 13 14 15→False:=j44 g 8 15 11 12 13 14 l8_11 l11_12 l12_15 l8_13 l13_14 l14_15
private lemma o1101 (g:Ctx):T g 8 11 13→T g 11 13 15→F g 8 10 12→F g 10 12 15→False:=j44 g 8 15 11 13 10 12 l8_11 l11_13 l13_15 l8_10 l10_12 l12_15
private lemma o1102 (g:Ctx):T g 8 11 13→T g 11 13 15→F g 8 10 14→F g 10 14 15→False:=j44 g 8 15 11 13 10 14 l8_11 l11_13 l13_15 l8_10 l10_14 l14_15
private lemma o1103 (g:Ctx):T g 8 11 14→T g 11 14 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 11 14 10 13 l8_11 l11_14 l14_15 l8_10 l10_13 l13_15
private lemma o1104 (g:Ctx):T g 8 11 14→T g 11 14 15→F g 8 12 13→F g 12 13 15→False:=j44 g 8 15 11 14 12 13 l8_11 l11_14 l14_15 l8_12 l12_13 l13_15
private lemma o1105 (g:Ctx):T g 8 12 14→T g 12 14 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 12 14 10 13 l8_12 l12_14 l14_15 l8_10 l10_13 l13_15
private lemma o1106 (g:Ctx):T g 8 9 15→F g 8 10 13→F g 10 13 14→F g 13 14 15→False:=j35 g 8 15 9 10 13 14 l8_9 l9_15 l8_10 l10_13 l13_14 l14_15
private lemma o1107 (g:Ctx):T g 8 9 15→F g 8 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 8 15 9 12 13 14 l8_9 l9_15 l8_12 l12_13 l13_14 l14_15
private lemma o1108 (g:Ctx):T g 9 12 14→T g 12 14 15→F g 9 10 13→F g 10 13 15→False:=j44 g 9 15 12 14 10 13 l9_12 l12_14 l14_15 l9_10 l10_13 l13_15
private lemma o1109 (g:Ctx):T g 9 12 14→T g 12 14 15→F g 9 11 13→F g 11 13 15→False:=j44 g 9 15 12 14 11 13 l9_12 l12_14 l14_15 l9_11 l11_13 l13_15
private lemma o1110 (g:Ctx):T g 9 12 15→F g 9 10 13→F g 10 13 14→F g 13 14 15→False:=j35 g 9 15 12 10 13 14 l9_12 l12_15 l9_10 l10_13 l13_14 l14_15
private lemma o1111 (g:Ctx):T g 9 12 15→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=j35 g 9 15 12 11 13 14 l9_12 l12_15 l9_11 l11_13 l13_14 l14_15
private lemma o1112 (g:Ctx):T g 9 14 15→F g 9 11 12→F g 11 12 13→F g 12 13 15→False:=j35 g 9 15 14 11 12 13 l9_14 l14_15 l9_11 l11_12 l12_13 l13_15
private lemma o1113 (g:Ctx):T g 6 7 8→False:=hu0_0 g
private lemma o1114 (g:Ctx):T g 7 8 9→False:=hu1_0 g
private lemma o1115 (g:Ctx):F g 5 6 7→False:=hu2_0 g
private lemma o1116 (g:Ctx):T g 12 13 14→False:=hn5 g
private lemma o1117 (g:Ctx):F g 6 9 11→False:=hu6_0 g
private lemma o1118 (g:Ctx):T g 1 2 3→False:=hn8 g
private lemma o1119 (g:Ctx):T g 7 8 11→False:=hn9 g
private lemma o1120 (g:Ctx):T g 5 6 9→False:=hn11 g
private lemma o1121 (g:Ctx):F g 7 8 10→False:=hu12_0 g
private lemma o1122 (g:Ctx):T g 2 5 6→False:=hn14 g
private lemma o1123 (g:Ctx):F g 5 7 8→False:=hu15_0 g

private lemma r0 (g:Ctx):T g 9 11 12→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>o392 g p u3 a0
 have u8:=t fun p=>o1040 g u3 a0 u0 p
 have u9:=t fun p=>o199 g u6 u5 p
 have u10:=f fun p=>o418 g u6 u5 p
 have u11:=f fun p=>o422 g u6 u8 p
 have u12:=t fun p=>o706 g u10 p u2 a1
 have u13:=f fun p=>o1107 g p u11 u2 a1
 have u14:=f fun p=>o426 g u9 p u12
 have u15:=t fun p=>o665 g p u0 u1 u13
 have u16:=f fun p=>o1082 g p u0 u1 u13
 have u17:=t fun p=>o1041 g u3 a0 p u14
 have u18:=t fun p=>o565 g u4 p u7 u16
 o337 g u18 u15 u17
private lemma r1 (g:Ctx):T g 8 13 15→T g 1 9 11→T g 2 9 11→F g 5 8 11→T g 0 1 2→F g 4 8 11→T g 5 8 13→T g 4 8 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o403 g p a6 a0
 have u1:=f fun p=>o361 g p a7 a0
 have u2:=t fun p=>o853 g a2 p u0 a3
 have u3:=t fun p=>o787 g a1 p u1 a5
 o268 g a4 u3 u2
private lemma r2 (g:Ctx):T g 1 9 12→T g 2 9 11→F g 2 4 7→F g 13 14 15→F g 3 4 8→F g 1 2 7→F g 2 3 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>r0 g p a3
 have u10:=f fun p=>o25 g u3 a6 p
 have u11:=t fun p=>o808 g a0 u3 a6 p
 have u12:=f fun p=>o218 g u0 u4 p
 have u13:=f fun p=>o190 g u1 p u5
 have u14:=t fun p=>o199 g u8 u6 p
 have u15:=f fun p=>o390 g p u8 u6
 have u16:=f fun p=>o399 g p u8 u6
 have u17:=t fun p=>o51 g p u9 a0
 have u18:=t fun p=>o707 g u9 p u2 a3
 have u19:=f fun p=>o37 g u10 u7 p
 have u20:=t fun p=>o198 g u14 u6 p
 have u21:=f fun p=>o127 g u15 u13 p
 have u22:=t fun p=>o560 g u3 p u15 u13
 have u23:=t fun p=>o781 g u17 u3 a6 p
 have u24:=t fun p=>o792 g u17 a5 p u4
 have u25:=t fun p=>o819 g a0 u19 u5 p
 have u26:=f fun p=>o124 g u21 u5 p
 have u27:=f fun p=>o335 g u22 p u20
 have u28:=f fun p=>o394 g u23 p u18
 have u29:=t fun p=>o1043 g u25 u0 u4 p
 have u30:=t fun p=>o459 g p u3 a6 u26
 have u31:=t fun p=>o565 g u3 a6 u26 p
 have u32:=t fun p=>o812 g a0 u10 p u28
 have u33:=f fun p=>o409 g p u29 u18
 have u34:=f fun p=>o436 g p u29 u18
 have u35:=t fun p=>o1087 g u31 p u2 a3
 have u36:=t fun p=>o926 g u11 u35 a4 p
 have u37:=t fun p=>o927 g u11 u35 u27 p
 have u38:=f fun p=>r1 g p u17 a1 u34 u30 u33 u37 u36
 have u39:=t fun p=>o1083 g u31 u0 p u38
 have u40:=f fun p=>o374 g u24 u39 p
 have u41:=f fun p=>o1100 g u29 p u40 a3
 have u42:=t fun p=>o1084 g u31 u12 p u41
 have u43:=f fun p=>o408 g p u42 u18
 have u44:=f fun p=>o431 g p u42 u18
 have u45:=t fun p=>o786 g u17 p a2 u43
 have u46:=t fun p=>o851 g u32 p u16 u44
 o268 g u30 u45 u46
private lemma r3 (g:Ctx):F g 9 12 14→T g 6 7 10→F g 13 14 15→F g 2 3 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=f fun p=>r0 g p a2
 have u11:=t fun p=>o216 g u0 p a1
 have u12:=t fun p=>o191 g u2 a1 p
 have u13:=f fun p=>o301 g p u2 a1
 have u14:=f fun p=>o389 g p u2 a1
 have u15:=f fun p=>o397 g p u2 a1
 have u16:=f fun p=>o253 g a0 u3 p
 have u17:=f fun p=>o267 g u3 a2 p
 have u18:=f fun p=>o25 g u4 a3 p
 have u19:=f fun p=>o96 g u8 u6 p
 have u20:=t fun p=>o638 g u8 u6 p a0
 have u21:=t fun p=>o707 g u10 p u3 a2
 have u22:=t fun p=>o192 g u12 u11 p
 have u23:=f fun p=>o125 g u14 u6 p
 have u24:=f fun p=>o153 g u15 u6 p
 have u25:=t fun p=>o540 g u13 u6 p u16
 have u26:=f fun p=>o266 g u17 a2 p
 have u27:=t fun p=>o595 g u18 p u0 u1
 have u28:=f fun p=>o95 g u19 u6 p
 have u29:=t fun p=>o1043 g u20 u0 u5 p
 have u30:=f fun p=>o124 g u23 u6 p
 have u31:=f fun p=>o152 g u24 u6 p
 have u32:=t fun p=>o1053 g u25 u0 u5 p
 have u33:=t fun p=>o104 g u27 a1 p
 have u34:=f fun p=>o41 g u18 u28 p
 have u35:=f fun p=>o72 g a3 u28 p
 have u36:=f fun p=>o436 g p u29 u21
 have u37:=t fun p=>o459 g p u4 a3 u30
 have u38:=f fun p=>o773 g p u4 a3 u30
 have u39:=t fun p=>o240 g u32 u21 p
 have u40:=t fun p=>o103 g u33 a1 p
 have u41:=t fun p=>o600 g u34 p a0 u26
 have u42:=t fun p=>o568 g u4 u35 p u10
 have u43:=t fun p=>o620 g u38 p a0 u26
 have u44:=f fun p=>o422 g u9 p u39
 have u45:=f fun p=>o273 g u37 p u40
 have u46:=t fun p=>o107 g p u10 u41
 have u47:=t fun p=>o996 g u43 p u0 u44
 have u48:=t fun p=>o164 g u47 a1 p
 have u49:=f fun p=>o380 g p u47 a1
 have u50:=t fun p=>o163 g u48 a1 p
 have u51:=t fun p=>o166 g u48 u11 p
 have u52:=t fun p=>o550 g u4 p u49 u31
 have u53:=f fun p=>o331 g u52 p u50
 have u54:=f fun p=>o332 g u52 p u51
 have u55:=t fun p=>o897 g u42 u53 p u5
 have u56:=f fun p=>o357 g p u55 u7
 have u57:=f fun p=>r2 g p u46 u56 a2 u54 u45 a3
 have u58:=t fun p=>o498 g p u57 a0 u26
 have u59:=t fun p=>o730 g u58 p a3 u30
 have u60:=t fun p=>o732 g u58 p u15 u6
 have u61:=f fun p=>o280 g u59 u52 p
 have u62:=f fun p=>o297 g u60 p u22
 o893 g u42 u61 u62 u36
private lemma r4 (g:Ctx):T g 6 7 10→F g 2 3 6→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=f fun p=>r0 g p a2
 have u11:=t fun p=>r3 g p a0 a2 a1
 have u12:=f fun p=>o301 g p u2 a0
 have u13:=f fun p=>o389 g p u2 a0
 have u14:=f fun p=>o397 g p u2 a0
 have u15:=f fun p=>o25 g u4 a1 p
 have u16:=f fun p=>o218 g u0 u5 p
 have u17:=f fun p=>o96 g u8 u6 p
 have u18:=f fun p=>o399 g p u9 u7
 have u19:=t fun p=>o707 g u10 p u3 a2
 have u20:=t fun p=>o254 g p u3 u11
 have u21:=f fun p=>o19 g u12 u6 p
 have u22:=f fun p=>o125 g u13 u6 p
 have u23:=f fun p=>o153 g u14 u6 p
 have u24:=t fun p=>o595 g u15 p u0 u1
 have u25:=f fun p=>o95 g u17 u6 p
 have u26:=f fun p=>o18 g u21 u6 p
 have u27:=f fun p=>o124 g u22 u6 p
 have u28:=f fun p=>o152 g u23 u6 p
 have u29:=f fun p=>o289 g p u24 a0
 have u30:=f fun p=>o72 g a1 u25 p
 have u31:=t fun p=>o459 g p u4 a1 u27
 have u32:=t fun p=>o562 g u4 a1 u27 p
 have u33:=t fun p=>o565 g u4 a1 u27 p
 have u34:=f fun p=>o773 g p u4 a1 u27
 have u35:=f fun p=>o8 g u29 u26 p
 have u36:=t fun p=>o568 g u4 u30 p u10
 have u37:=t fun p=>o1043 g u32 u0 u5 p
 have u38:=t fun p=>o1048 g u32 u20 u0 p
 have u39:=f fun p=>o424 g u9 u38 p
 have u40:=f fun p=>o1100 g u37 p u39 a2
 have u41:=t fun p=>o523 g u35 p u10 u40
 have u42:=t fun p=>o616 g u34 p u10 u40
 have u43:=t fun p=>o1084 g u33 u16 p u40
 have u44:=t fun p=>o984 g u42 p u0 u5
 have u45:=f fun p=>o408 g p u43 u19
 have u46:=f fun p=>o431 g p u43 u19
 have u47:=t fun p=>o164 g u44 a0 p
 have u48:=f fun p=>o380 g p u44 a0
 have u49:=t fun p=>o852 g u41 p u18 u46
 have u50:=t fun p=>o892 g u36 p u18 u46
 have u51:=t fun p=>o163 g u47 a0 p
 have u52:=t fun p=>o550 g u4 p u48 u28
 have u53:=f fun p=>o268 g u31 p u49
 have u54:=f fun p=>o280 g p u52 u50
 have u55:=f fun p=>o331 g u52 p u51
 have u56:=f fun p=>o730 g p u54 a1 u27
 have u57:=t fun p=>o897 g u36 u55 p u5
 have u58:=t fun p=>o494 g u56 p u10 u40
 have u59:=f fun p=>o357 g p u57 u7
 o786 g u58 u53 u59 u45
private lemma r5 (g:Ctx):F g 2 4 7→F g 2 3 6→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=f fun p=>r0 g p a2
 have u11:=f fun p=>r4 g p a1 a2
 have u12:=f fun p=>o25 g u4 a1 p
 have u13:=f fun p=>o190 g u2 p u6
 have u14:=f fun p=>o227 g u7 p u5
 have u15:=f fun p=>o96 g u8 u6 p
 have u16:=t fun p=>o199 g u9 u7 p
 have u17:=f fun p=>o390 g p u9 u7
 have u18:=f fun p=>o399 g p u9 u7
 have u19:=f fun p=>o418 g u9 u7 p
 have u20:=f fun p=>o419 g u9 u7 p
 have u21:=t fun p=>o707 g u10 p u3 a2
 have u22:=t fun p=>o595 g u12 p u0 u1
 have u23:=f fun p=>o95 g u15 u6 p
 have u24:=t fun p=>o198 g u16 u7 p
 have u25:=f fun p=>o127 g u17 u13 p
 have u26:=t fun p=>o560 g u4 p u17 u13
 have u27:=f fun p=>o157 g u18 u13 p
 have u28:=t fun p=>o706 g u19 p u3 a2
 have u29:=f fun p=>o83 g p u22 a0
 have u30:=f fun p=>o41 g u12 u23 p
 have u31:=f fun p=>o124 g u25 u6 p
 have u32:=f fun p=>o335 g u26 p u24
 have u33:=f fun p=>o152 g u27 u6 p
 have u34:=f fun p=>o426 g u16 p u28
 have u35:=t fun p=>o459 g p u4 a1 u31
 have u36:=t fun p=>o562 g u4 a1 u31 p
 have u37:=t fun p=>o565 g u4 a1 u31 p
 have u38:=t fun p=>o1043 g u36 u0 u5 p
 have u39:=t fun p=>o1044 g u36 u11 u14 p
 have u40:=t fun p=>o1082 g u37 u0 u1 p
 have u41:=t fun p=>o1087 g u37 p u3 a2
 have u42:=f fun p=>o436 g p u38 u21
 have u43:=f fun p=>o396 g p u39 u21
 have u44:=t fun p=>o1106 g u40 u20 p a2
 have u45:=f fun p=>o428 g u16 p u44
 have u46:=f fun p=>o1049 g u36 p u11 u45
 have u47:=f fun p=>o1051 g p u21 u11 u45
 have u48:=t fun p=>o599 g u30 p u46 u3
 have u49:=t fun p=>o626 g p u46 u3 a2
 have u50:=t fun p=>o107 g p u10 u48
 have u51:=t fun p=>o870 g u48 u29 p u47
 have u52:=t fun p=>o871 g u48 a0 p u34
 have u53:=t fun p=>o51 g p u10 u49
 have u54:=t fun p=>o808 g u49 u4 a1 p
 have u55:=f fun p=>o887 g p u51 u32 u42
 have u56:=t fun p=>o172 g u52 u7 p
 have u57:=t fun p=>o784 g u53 u4 p u43
 have u58:=t fun p=>o928 g u54 u41 p u45
 have u59:=t fun p=>o550 g u4 p u55 u33
 have u60:=t fun p=>o77 g u57 u58 p
 have u61:=f fun p=>o332 g u59 p u56
 have u62:=f fun p=>o273 g u35 p u60
 r2 g u49 u50 a0 a2 u61 u62 a1
private lemma r6 (g:Ctx):T g 4 7 10→T g 8 11 12→F g 13 14 15→T g 4 6 7→F g 6 11 12→T g 0 9 12→T g 6 12 13→T g 1 9 12→F g 3 4 9→F g 0 2 3→T g 3 4 7→T g 1 4 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r0 g p a2
 have u9:=t fun p=>o117 g a10 a0 p
 have u10:=f fun p=>o331 g p a10 a0
 have u11:=f fun p=>o278 g p a11 a0
 have u12:=t fun p=>o704 g a4 p u1 a2
 have u13:=t fun p=>o776 g a11 a0 u3 p
 have u14:=f fun p=>o190 g u0 p u5
 have u15:=f fun p=>o322 g a11 p u6
 have u16:=t fun p=>o199 g u7 u6 p
 have u17:=f fun p=>o390 g p u7 u6
 have u18:=t fun p=>o51 g p u8 a7
 have u19:=t fun p=>o116 g u9 a0 p
 have u20:=t fun p=>o456 g p u3 u10 a8
 have u21:=t fun p=>o504 g a9 u10 a8 p
 have u22:=t fun p=>o758 g a5 a9 u10 p
 have u23:=f fun p=>o436 g p a1 u12
 have u24:=f fun p=>o981 g p u2 u15 u4
 have u25:=t fun p=>o198 g u16 u6 p
 have u26:=t fun p=>o508 g a9 p u17 u14
 have u27:=t fun p=>o77 g u13 u19 p
 have u28:=t fun p=>o1025 g u21 p u1 a2
 have u29:=t fun p=>o500 g a9 u10 p u24
 have u30:=f fun p=>o335 g u26 p u25
 have u31:=f fun p=>o273 g u20 p u27
 have u32:=f fun p=>o385 g u29 p a6
 have u33:=f fun p=>o887 g u29 p u30 u23
 have u34:=t fun p=>o792 g u18 u31 p u4
 have u35:=t fun p=>o757 g a5 u11 p u32
 have u36:=t fun p=>o1023 g u21 u33 a4 p
 have u37:=t fun p=>o766 g u35 a3 u3 p
 have u38:=t fun p=>o1100 g a1 u36 p a2
 have u39:=f fun p=>o345 g u37 p u6
 have u40:=f fun p=>o374 g u34 p u38
 o924 g u22 u28 u39 u40
private lemma r7 (g:Ctx):F g 2 3 6→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=f fun p=>r0 g p a1
 have u11:=f fun p=>r4 g p a0 a1
 have u12:=t fun p=>r5 g p a0 a1
 have u13:=f fun p=>o190 g u2 p u6
 have u14:=f fun p=>o227 g u7 p u5
 have u15:=f fun p=>o96 g u8 u6 p
 have u16:=t fun p=>o199 g u9 u7 p
 have u17:=f fun p=>o364 g p u9 u7
 have u18:=f fun p=>o390 g p u9 u7
 have u19:=f fun p=>o419 g u9 u7 p
 have u20:=t fun p=>o707 g u10 p u3 a1
 have u21:=f fun p=>o357 g u12 p u7
 have u22:=f fun p=>o95 g u15 u6 p
 have u23:=t fun p=>o198 g u16 u7 p
 have u24:=t fun p=>o80 g p u17 u12
 have u25:=f fun p=>o127 g u18 u13 p
 have u26:=t fun p=>o560 g u4 p u18 u13
 have u27:=f fun p=>o72 g a0 u22 p
 have u28:=f fun p=>o124 g u25 u6 p
 have u29:=f fun p=>o335 g u26 p u23
 have u30:=t fun p=>o568 g u4 u27 p u10
 have u31:=t fun p=>o459 g p u4 a0 u28
 have u32:=t fun p=>o562 g u4 a0 u28 p
 have u33:=t fun p=>o563 g u4 a0 u28 p
 have u34:=t fun p=>o565 g u4 a0 u28 p
 have u35:=f fun p=>o773 g p u4 a0 u28
 have u36:=t fun p=>o897 g u30 p u21 u5
 have u37:=f fun p=>o268 g u31 p u24
 have u38:=t fun p=>o1043 g u32 u0 u5 p
 have u39:=t fun p=>o1044 g u32 u11 u14 p
 have u40:=t fun p=>o1053 g u33 u0 u5 p
 have u41:=t fun p=>o1082 g u34 u0 u1 p
 have u42:=t fun p=>o1087 g u34 p u3 a1
 have u43:=f fun p=>o395 g p u38 u20
 have u44:=f fun p=>o436 g p u38 u20
 have u45:=f fun p=>o396 g p u39 u20
 have u46:=t fun p=>o240 g u40 u20 p
 have u47:=t fun p=>o1106 g u41 u19 p a1
 have u48:=f fun p=>o422 g u9 p u46
 have u49:=f fun p=>o428 g u16 p u47
 have u50:=f fun p=>o1049 g u32 p u11 u49
 have u51:=f fun p=>o1051 g p u20 u11 u49
 have u52:=t fun p=>o548 g p u50 u3 a1
 have u53:=t fun p=>o619 g u35 p u50 u3
 have u54:=t fun p=>o626 g p u50 u3 a1
 have u55:=t fun p=>o182 g p u10 u53
 have u56:=t fun p=>o996 g u53 p u0 u48
 have u57:=t fun p=>o51 g p u10 u54
 have u58:=t fun p=>o808 g u54 u4 a0 p
 have u59:=t fun p=>o818 g u54 p u21 u48
 have u60:=f fun p=>o888 g p u55 u29 u44
 have u61:=t fun p=>o783 g u57 u4 p u43
 have u62:=t fun p=>o784 g u57 u4 p u45
 have u63:=t fun p=>o928 g u58 u42 p u49
 have u64:=t fun p=>o929 g u58 u42 p u19
 have u65:=t fun p=>o77 g u62 u63 p
 have u66:=f fun p=>o284 g p u61 u64
 have u67:=f fun p=>o273 g u31 p u65
 have u68:=f fun p=>r6 g p u38 a1 u56 u51 u52 u42 u54 u60 u66 u36 u59
 have u69:=t fun p=>o792 g u57 u67 p u5
 have u70:=f fun p=>o1002 g p u42 u68 u49
 have u71:=t fun p=>o114 g p u70 u58
 have u72:=t fun p=>o809 g u54 u37 p u70
 have u73:=t fun p=>o115 g p u70 u71
 have u74:=f fun p=>o55 g p u72 a0
 have u75:=f fun p=>o887 g u73 p u29 u44
 have u76:=t fun p=>o504 g u66 u74 u60 p
 have u77:=t fun p=>o760 g u52 p u75 u51
 have u78:=t fun p=>o1023 g u76 u75 u51 p
 have u79:=t fun p=>o1025 g u76 p u3 a1
 have u80:=t fun p=>o723 g u77 u56 u66 p
 have u81:=t fun p=>o1100 g u38 u78 p a1
 have u82:=f fun p=>o345 g u80 p u7
 have u83:=f fun p=>o374 g u69 p u81
 o924 g u71 u79 u82 u83
private lemma r8 (g:Ctx):F g 7 8 13→F g 3 7 8→F g 2 3 4→F g 13 14 15→T g 3 4 12→T g 6 9 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=t fun p=>o1123 g p
 have u4:=t fun p=>o676 g a1 a0 p a3
 have u5:=f fun p=>o924 g a4 p a1 a0
 have u6:=f fun p=>o1048 g a5 p u0 a0
 have u7:=t fun p=>o245 g p u1 u4
 have u8:=f fun p=>o1025 g p u5 u1 a3
 have u9:=t fun p=>o690 g p u6 u1 a3
 have u10:=f fun p=>o423 g u3 p u7
 have u11:=t fun p=>o555 g u2 a2 p u8
 o899 g u11 u9 a1 u10
private lemma r9 (g:Ctx):F g 4 9 11→F g 6 7 10→T g 8 11 12→F g 11 13 14→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>o1117 g p
 have u2:=t fun p=>o1121 g p
 have u3:=t fun p=>o1123 g p
 have u4:=t fun p=>o689 g a0 p a3 a4
 have u5:=f fun p=>r0 g p a4
 have u6:=f fun p=>o267 g u0 a4 p
 have u7:=t fun p=>o199 g u3 u2 p
 have u8:=f fun p=>o419 g u3 u2 p
 have u9:=t fun p=>o1046 g u1 u4 a1 p
 have u10:=f fun p=>o266 g u6 a4 p
 have u11:=f fun p=>o428 g u7 u9 p
 have u12:=t fun p=>o688 g a0 u5 p u10
 o1093 g a2 u12 u8 u11
private lemma r10 (g:Ctx):T g 1 9 12→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r0 g p a2
 have u9:=t fun p=>r7 g p a2
 have u10:=f fun p=>o267 g u1 a2 p
 have u11:=t fun p=>o807 g a0 u2 a1 p
 have u12:=t fun p=>o199 g u7 u5 p
 have u13:=f fun p=>o419 g u7 u5 p
 have u14:=t fun p=>o51 g p u8 a0
 have u15:=t fun p=>o707 g u8 p u1 a2
 have u16:=t fun p=>o57 g a1 p u9
 have u17:=t fun p=>o64 g p u6 u9
 have u18:=f fun p=>o65 g u9 p u6
 have u19:=f fun p=>o266 g u10 a2 p
 have u20:=t fun p=>o198 g u12 u5 p
 have u21:=t fun p=>o780 g u14 u2 a1 p
 have u22:=t fun p=>o917 g u11 u18 u4 p
 have u23:=f fun p=>o335 g u17 p u20
 have u24:=f fun p=>o388 g u21 p u15
 have u25:=t fun p=>o891 g u21 p u0 u3
 have u26:=t fun p=>o1043 g u22 u0 u3 p
 have u27:=t fun p=>o71 g u9 u25 p
 have u28:=f fun p=>o283 g p u9 u25
 have u29:=f fun p=>o337 g u9 u25 p
 have u30:=f fun p=>o180 g p u26 u24
 have u31:=f fun p=>o409 g p u26 u15
 have u32:=f fun p=>o436 g p u26 u15
 have u33:=f fun p=>o345 g u27 p u5
 have u34:=t fun p=>o686 g u30 p u1 a2
 have u35:=f fun p=>o887 g u16 p u23 u32
 have u36:=t fun p=>r8 g p u33 a1 a2 u11 u22
 have u37:=f fun p=>o422 g u7 p u34
 have u38:=f fun p=>o424 g u7 u36 p
 have u39:=t fun p=>o675 g u33 u37 p u19
 have u40:=f fun p=>o1100 g u26 p u38 a2
 have u41:=t fun p=>o242 g u26 u39 p
 have u42:=f fun p=>o188 g u24 u40 p
 have u43:=f fun p=>o243 g u41 p u38
 have u44:=f fun p=>o181 g u31 u42 p
 have u45:=t fun p=>r9 g p u29 u26 u43 a2
 have u46:=f fun p=>o888 g p u45 u23 u32
 have u47:=t fun p=>o504 g u28 a1 u46 p
 have u48:=t fun p=>o178 g u44 p u47
 have u49:=t fun p=>o1023 g u47 u35 p u40
 have u50:=t fun p=>o1106 g u48 u13 p a2
 have u51:=t fun p=>o1051 g u49 u15 u29 p
 o428 g u12 u51 u50
private lemma r11 (g:Ctx):F g 6 7 10→T g 6 9 12→F g 2 3 4→F g 13 14 15→T g 8 11 12→F g 11 13 14→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>r0 g p a3
 have u8:=t fun p=>r7 g p a3
 have u9:=f fun p=>r10 g p a2 a3
 have u10:=t fun p=>r9 g p a0 a4 a5 a3
 have u11:=f fun p=>o190 g u0 p u3
 have u12:=t fun p=>o199 g u6 u4 p
 have u13:=f fun p=>o399 g p u6 u4
 have u14:=f fun p=>o419 g u6 u4 p
 have u15:=t fun p=>o707 g u7 p u1 a3
 have u16:=t fun p=>o64 g p u5 u8
 have u17:=t fun p=>o626 g u9 p u1 a3
 have u18:=f fun p=>o197 g u6 p u11
 have u19:=t fun p=>o198 g u12 u4 p
 have u20:=t fun p=>o549 g u2 a2 p u13
 have u21:=f fun p=>o436 g p a4 u15
 have u22:=t fun p=>o1049 g a1 u17 a0 p
 have u23:=f fun p=>o335 g u16 p u19
 have u24:=f fun p=>o379 g u20 p u19
 have u25:=f fun p=>o428 g u12 u22 p
 have u26:=f fun p=>o888 g p u10 u23 u21
 have u27:=f fun p=>o1106 g p u14 u25 a3
 have u28:=t fun p=>o555 g u2 a2 u26 p
 o1022 g u28 u24 u18 u27
private lemma r12 (g:Ctx):F g 8 13 14→T g 8 11 12→F g 13 14 15→F g 2 3 4→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>o1100 g a1 p a0 a2
 have u10:=f fun p=>r0 g p a2
 have u11:=t fun p=>r7 g p a2
 have u12:=f fun p=>o267 g u3 a2 p
 have u13:=f fun p=>o302 g p u8 u7
 have u14:=t fun p=>o234 g p u10 a1
 have u15:=t fun p=>o54 g a3 p u11
 have u16:=f fun p=>o263 g u9 u12 p
 have u17:=f fun p=>o17 g p u2 u13
 have u18:=f fun p=>o1097 g u14 p a0 a2
 have u19:=f fun p=>o264 g u16 a2 p
 have u20:=t fun p=>o539 g u17 u6 p u18
 have u21:=t fun p=>o698 g u0 u5 p u19
 have u22:=f fun p=>o243 g u21 p a0
 have u23:=t fun p=>r11 g p u20 a3 a2 a1 u22
 have u24:=f fun p=>o337 g u11 p u23
 have u25:=f fun p=>o351 g u15 p u23
 have u26:=f fun p=>o886 g p u24 u0 u1
 have u27:=f fun p=>o984 g p u25 u0 u5
 o552 g u4 a3 u26 u27
private lemma r13 (g:Ctx):T g 8 11 12→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>r0 g p a2
 have u10:=t fun p=>r7 g p a2
 have u11:=f fun p=>r10 g p a1 a2
 have u12:=t fun p=>r12 g p a0 a2 a1
 have u13:=t fun p=>o199 g u8 u6 p
 have u14:=f fun p=>o302 g p u8 u6
 have u15:=f fun p=>o323 g p u8 u6
 have u16:=f fun p=>o399 g p u8 u6
 have u17:=f fun p=>o420 g u8 u6 p
 have u18:=t fun p=>o234 g p u9 a0
 have u19:=t fun p=>o707 g u9 p u2 a2
 have u20:=t fun p=>o64 g p u7 u10
 have u21:=f fun p=>o65 g u10 p u7
 have u22:=t fun p=>o626 g u11 p u2 a2
 have u23:=f fun p=>o424 g u8 p u12
 have u24:=t fun p=>o198 g u13 u6 p
 have u25:=f fun p=>o17 g p u1 u14
 have u26:=f fun p=>o50 g p u1 u15
 have u27:=f fun p=>o151 g p u1 u16
 have u28:=f fun p=>o436 g p a0 u19
 have u29:=f fun p=>o1045 g u3 p u0 u23
 have u30:=f fun p=>o1048 g p u22 u0 u23
 have u31:=f fun p=>o335 g u20 p u24
 have u32:=t fun p=>o539 g u25 u5 u30 p
 have u33:=f fun p=>o753 g p u25 u5 u30
 have u34:=f fun p=>o754 g p u25 u5 u30
 have u35:=f fun p=>o917 g p u21 u5 u30
 have u36:=f fun p=>o994 g p u27 u5 u30
 have u37:=t fun p=>o1096 g u18 u32 u17 p
 have u38:=t fun p=>o499 g u33 p u2 a2
 have u39:=t fun p=>o534 g u34 p u2 a2
 have u40:=t fun p=>o557 g u4 a1 u35 p
 have u41:=t fun p=>o553 g u4 a1 p u36
 have u42:=f fun p=>o430 g u13 p u37
 have u43:=t fun p=>o820 g u38 u26 u5 p
 have u44:=t fun p=>o942 g u39 p u0 u23
 have u45:=f fun p=>o888 g u41 p u31 u28
 have u46:=f fun p=>o337 g u10 u44 p
 have u47:=f fun p=>o183 g u45 u29 p
 have u48:=f fun p=>o1060 g u43 p u46 u42
 o1029 g u40 u47 u48 a2
private lemma r14 (g:Ctx):F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r7 g p a1
 have u11:=f fun p=>r13 g p a0 a1
 have u12:=f fun p=>o190 g u1 p u6
 have u13:=t fun p=>o199 g u9 u7 p
 have u14:=f fun p=>o399 g p u9 u7
 have u15:=f fun p=>o419 g u9 u7 p
 have u16:=f fun p=>o420 g u9 u7 p
 have u17:=f fun p=>o65 g u10 p u8
 have u18:=f fun p=>o341 g u10 p u3
 have u19:=t fun p=>o644 g p u0 u5 u11
 have u20:=t fun p=>o666 g p u0 u5 u11
 have u21:=f fun p=>o1043 g p u0 u5 u11
 have u22:=f fun p=>o197 g u9 p u12
 have u23:=t fun p=>o198 g u13 u7 p
 have u24:=f fun p=>o151 g p u1 u14
 have u25:=t fun p=>o549 g u4 a0 p u14
 have u26:=t fun p=>o70 g u10 u19 p
 have u27:=f fun p=>o283 g p u10 u20
 have u28:=f fun p=>o337 g u10 u20 p
 have u29:=f fun p=>o135 g u18 u21 p
 have u30:=f fun p=>o867 g p u8 u6 u21
 have u31:=f fun p=>o917 g p u17 u6 u21
 have u32:=f fun p=>o994 g p u24 u6 u21
 have u33:=f fun p=>o379 g u25 p u23
 have u34:=f fun p=>o345 g u26 p u7
 have u35:=t fun p=>o673 g u29 p u2 a1
 have u36:=t fun p=>o514 g u27 u30 p u2
 have u37:=t fun p=>o506 g u27 a0 u31 p
 have u38:=t fun p=>o502 g u27 a0 p u32
 have u39:=t fun p=>o1056 g u35 u0 u5 p
 have u40:=t fun p=>o940 g u36 u17 u6 p
 have u41:=t fun p=>o1026 g u37 u33 u22 p
 have u42:=f fun p=>o890 g u38 p u34 u5
 have u43:=t fun p=>o1106 g u41 u15 p a1
 have u44:=f fun p=>o428 g u13 p u43
 have u45:=f fun p=>o1046 g u3 p u28 u44
 have u46:=f fun p=>o183 g u42 u45 p
 have u47:=t fun p=>o1027 g u37 u42 u45 p
 have u48:=t fun p=>o1029 g u37 u46 p a1
 have u49:=t fun p=>o1102 g u39 u47 u16 p
 have u50:=t fun p=>o1060 g u40 u48 u28 p
 o430 g u13 u50 u49
private lemma r15 (g:Ctx):F g 8 11 12→F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r7 g p a2
 have u10:=t fun p=>r14 g p a2
 have u11:=f fun p=>o267 g u2 a2 p
 have u12:=t fun p=>o1038 g u3 u0 u1 p
 have u13:=t fun p=>o666 g p u0 u4 a0
 have u14:=f fun p=>o1043 g p u0 u4 a0
 have u15:=t fun p=>o199 g u8 u6 p
 have u16:=f fun p=>o419 g u8 u6 p
 have u17:=f fun p=>o823 g u10 p u7 u5
 have u18:=f fun p=>o266 g u11 a2 p
 have u19:=f fun p=>o283 g p u9 u13
 have u20:=f fun p=>o337 g u9 u13 p
 have u21:=f fun p=>o867 g p u7 u5 u14
 have u22:=t fun p=>o514 g u19 u21 p u2
 have u23:=t fun p=>o515 g u19 u21 p u18
 have u24:=t fun p=>o939 g u22 u17 a1 p
 have u25:=t fun p=>o965 g u23 u17 a1 p
 have u26:=t fun p=>o1046 g u3 u24 u20 p
 have u27:=t fun p=>o1090 g u12 u25 u16 p
 o428 g u15 u26 u27
private lemma r16 (g:Ctx):F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>r0 g p a1
 have u10:=t fun p=>r14 g p a1
 have u11:=t fun p=>r15 g p a0 a1
 have u12:=f fun p=>o302 g p u8 u6
 have u13:=f fun p=>o182 g a0 u9 p
 have u14:=f fun p=>o823 g u10 p u7 u5
 have u15:=f fun p=>o17 g p u1 u12
 have u16:=t fun p=>o690 g u13 p u2 a1
 have u17:=f fun p=>o121 g u14 a0 p
 have u18:=t fun p=>o660 g u14 a0 u9 p
 have u19:=f fun p=>o119 g u17 a0 p
 have u20:=t fun p=>o1100 g u11 u18 p a1
 have u21:=t fun p=>o568 g u4 p u19 u9
 have u22:=f fun p=>o424 g u8 p u20
 have u23:=f fun p=>o727 g p u21 u15 u5
 have u24:=f fun p=>o1045 g u3 p u0 u22
 have u25:=f fun p=>o1048 g p u16 u0 u22
 have u26:=f fun p=>o939 g p u14 a0 u24
 have u27:=f fun p=>o867 g p u7 u5 u25
 o514 g u23 u27 u26 u2
private lemma r17 (g:Ctx):F g 6 9 12→F g 5 8 11→F g 13 14 15→T g 8 9 12→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r7 g p a2
 have u11:=t fun p=>r14 g p a2
 have u12:=t fun p=>r16 g p a2
 have u13:=f fun p=>o190 g u1 p u6
 have u14:=t fun p=>o517 g p u8 u6 a0
 have u15:=t fun p=>o639 g u8 u6 a0 p
 have u16:=f fun p=>o867 g p u8 u6 a0
 have u17:=t fun p=>o199 g u9 u7 p
 have u18:=f fun p=>o399 g p u9 u7
 have u19:=f fun p=>o420 g u9 u7 p
 have u20:=f fun p=>o65 g u10 p u8
 have u21:=t fun p=>o984 g u12 p u0 u5
 have u22:=t fun p=>o1097 g a3 u15 p a2
 have u23:=t fun p=>o575 g u4 u16 p u2
 have u24:=t fun p=>o198 g u17 u7 p
 have u25:=f fun p=>o151 g p u1 u18
 have u26:=f fun p=>o157 g u18 u13 p
 have u27:=t fun p=>o1096 g a3 u15 u19 p
 have u28:=f fun p=>o922 g p u20 u6 a0
 have u29:=f fun p=>o328 g u11 p u21
 have u30:=f fun p=>o424 g u9 p u22
 have u31:=t fun p=>o940 g u23 u20 u6 p
 have u32:=f fun p=>o288 g u14 p u24
 have u33:=t fun p=>o628 g p u25 u6 a0
 have u34:=f fun p=>o152 g u26 u6 p
 have u35:=f fun p=>o430 g u17 p u27
 have u36:=t fun p=>o942 g u23 p u0 u30
 have u37:=f fun p=>o1045 g u3 p u0 u30
 have u38:=f fun p=>o838 g u10 p u32 a1
 have u39:=f fun p=>o337 g u10 u36 p
 have u40:=t fun p=>o1111 g u15 u37 p a2
 have u41:=f fun p=>o1060 g u31 p u39 u35
 have u42:=f fun p=>o1061 g p u40 u39 u35
 have u43:=f fun p=>o138 g u38 u42 p
 have u44:=t fun p=>o938 g u23 u29 p u42
 have u45:=f fun p=>o137 g u43 u42 p
 have u46:=f fun p=>o845 g p u44 u32 a1
 have u47:=t fun p=>o582 g p u46 u34 a0
 have u48:=f fun p=>o268 g p u47 u33
 have u49:=t fun p=>o461 g u48 u4 p u28
 have u50:=t fun p=>o466 g u48 u4 u16 p
 have u51:=f fun p=>o841 g u49 p u32 a1
 have u52:=t fun p=>o976 g u50 p u41 a2
 o143 g u51 u45 u52
private lemma r18 (g:Ctx):T g 4 6 12→F g 3 6 12→T g 0 9 12→T g 1 3 7→F g 1 2 4→T g 3 6 7→T g 2 4 8→T g 6 12 13→F g 7 8 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1121 g p
 have u1:=t fun p=>o1001 g a0 a7 p a8
 have u2:=f fun p=>o229 g u0 p a8
 have u3:=f fun p=>o357 g p u1 u0
 have u4:=t fun p=>o1003 g a0 a7 p u2
 have u5:=f fun p=>o764 g p a5 a4 u3
 have u6:=f fun p=>o287 g p a6 u4
 have u7:=t fun p=>o756 g a2 p u5 a1
 o713 g u7 a3 u6 u3
private lemma r19 (g:Ctx):F g 2 3 12→T g 0 9 12→T g 3 6 7→T g 4 6 11→F g 5 8 11→T g 3 4 5→T g 1 9 12→T g 1 3 7→F g 7 8 13→F g 4 8 11→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>o167 g p a9 a3
 have u7:=f fun p=>r0 g p a10
 have u8:=t fun p=>r7 g p a10
 have u9:=t fun p=>r10 g a6 p a10
 have u10:=f fun p=>o30 g u2 a0 p
 have u11:=t fun p=>o755 g a1 p u2 a0
 have u12:=t fun p=>o982 g a3 p u0 u3
 have u13:=f fun p=>o364 g p u5 u4
 have u14:=f fun p=>o378 g a5 p u5
 have u15:=t fun p=>o51 g p u7 a6
 have u16:=f fun p=>o74 g u8 p a0
 have u17:=f fun p=>o75 g u8 p a0
 have u18:=f fun p=>o329 g u9 p u6
 have u19:=f fun p=>o29 g u10 a0 p
 have u20:=t fun p=>o821 g u8 a2 p u14
 have u21:=t fun p=>o645 g u16 p u1 a10
 have u22:=f fun p=>o46 g p a6 u19
 have u23:=f fun p=>o268 g u11 p u20
 have u24:=t fun p=>o816 g a6 u22 p u7
 have u25:=t fun p=>o787 g u15 u23 p a9
 have u26:=f fun p=>r18 g p u17 a1 a7 u23 a2 u25 u21 a8
 have u27:=f fun p=>o165 g u12 p u26
 have u28:=t fun p=>o809 g a6 u23 p u26
 have u29:=t fun p=>o814 g a6 p u18 u26
 have u30:=t fun p=>o810 g a6 u23 p u27
 have u31:=t fun p=>o845 g u28 a3 p a4
 have u32:=f fun p=>o357 g u30 p u4
 have u33:=f fun p=>o270 g u11 p u31
 have u34:=t fun p=>o897 g u24 p u32 u3
 o763 g u29 u34 u33 u13
private lemma r20 (g:Ctx):F g 4 6 12→F g 1 2 7→T g 3 6 7→T g 1 9 12→F g 6 11 12→T g 0 9 12→T g 4 6 11→F g 5 8 11→T g 3 4 5→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>o1121 g p
 have u2:=t fun p=>o1123 g p
 have u3:=t fun p=>r7 g p a9
 have u4:=t fun p=>r10 g a3 p a9
 have u5:=t fun p=>o685 g a0 p u0 a9
 have u6:=t fun p=>o199 g u2 u1 p
 have u7:=f fun p=>o364 g p u2 u1
 have u8:=f fun p=>o378 g a8 p u2
 have u9:=f fun p=>o330 g u4 p a6
 have u10:=f fun p=>o344 g u3 p u5
 have u11:=t fun p=>o198 g u6 u1 p
 have u12:=t fun p=>o821 g u3 a2 p u8
 have u13:=t fun p=>o814 g a3 p u9 a0
 have u14:=f fun p=>o274 g p u13 a8
 have u15:=t fun p=>o756 g a5 u14 p u10
 have u16:=t fun p=>o765 g u15 a2 p u7
 have u17:=f fun p=>o309 g u16 p u11
 have u18:=f fun p=>o838 g u3 p u17 a7
 have u19:=f fun p=>o845 g p a6 u17 a7
 have u20:=t fun p=>o759 g a5 p u18 a4
 have u21:=t fun p=>o809 g a3 p u19 a0
 have u22:=t fun p=>o720 g u20 a2 p a1
 o268 g u22 u21 u12
private lemma r21 (g:Ctx):T g 1 2 4→F g 6 11 12→T g 0 9 12→T g 2 3 6→F g 5 8 11→F g 1 2 7→T g 3 6 7→T g 1 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1121 g p
 have u1:=t fun p=>o1123 g p
 have u2:=t fun p=>o31 g a0 a7 p
 have u3:=t fun p=>o199 g u1 u0 p
 have u4:=f fun p=>o320 g a7 p u1
 have u5:=t fun p=>o198 g u3 u0 p
 have u6:=t fun p=>o821 g a3 a6 p u4
 have u7:=f fun p=>o309 g u2 p u5
 have u8:=f fun p=>o268 g p a0 u6
 have u9:=f fun p=>o838 g a3 p u7 a4
 have u10:=f fun p=>o720 g p a6 u8 a5
 o759 g a2 u10 u9 a1
private lemma r22 (g:Ctx):T g 2 5 8→T g 4 6 12→F g 4 5 8→F g 13 14 15→T g 8 13 14→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1116 g p
 have u1:=f fun p=>o1119 g p
 have u2:=f fun p=>o1120 g p
 have u3:=t fun p=>o1121 g p
 have u4:=f fun p=>o1122 g p
 have u5:=t fun p=>r16 g p a3
 have u6:=f fun p=>o366 g a0 p a4
 have u7:=f fun p=>o228 g u3 p u1
 have u8:=f fun p=>o999 g a1 p a2 u6
 have u9:=t fun p=>o983 g u5 a2 p u7
 have u10:=f fun p=>o1087 g p u8 u0 a3
 have u11:=f fun p=>o288 g p a0 u9
 o520 g u11 u4 u2 u10
private lemma r23 (g:Ctx):T g 8 13 14→T g 3 6 7→F g 13 14 15→F g 5 8 11→F g 4 8 11→T g 3 12 13→F g 7 8 12→T g 6 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=f fun p=>r0 g p a2
 have u7:=t fun p=>r7 g p a2
 have u8:=t fun p=>r14 g p a2
 have u9:=t fun p=>r16 g p a2
 have u10:=t fun p=>o199 g u5 u4 p
 have u11:=f fun p=>o399 g p u5 u4
 have u12:=f fun p=>o424 g u5 p a0
 have u13:=t fun p=>o707 g u6 p u1 a2
 have u14:=t fun p=>o71 g u7 a1 p
 have u15:=t fun p=>o984 g u9 p u0 u3
 have u16:=t fun p=>o198 g u10 u4 p
 have u17:=t fun p=>o821 g u7 a1 p u11
 have u18:=f fun p=>o1045 g u2 p u0 u12
 have u19:=f fun p=>o1048 g a7 p u0 u12
 have u20:=f fun p=>o1050 g p u13 u0 u12
 have u21:=f fun p=>o345 g u14 p u4
 have u22:=f fun p=>o328 g u8 p u15
 have u23:=f fun p=>o349 g u17 p u16
 have u24:=t fun p=>o146 g p u19 a5
 have u25:=t fun p=>o548 g p u19 u1 a2
 have u26:=t fun p=>o626 g p u19 u1 a2
 have u27:=t fun p=>o680 g p u19 u1 a2
 have u28:=f fun p=>o934 g p u13 u21 u12
 have u29:=t fun p=>o145 g p u18 u24
 have u30:=t fun p=>o51 g p u6 u26
 have u31:=t fun p=>o815 g u26 p u21 a6
 have u32:=t fun p=>o920 g u27 u22 p u20
 have u33:=t fun p=>o893 g u29 p u23 a3
 have u34:=t fun p=>o798 g u30 p u23 a3
 have u35:=t fun p=>r19 g p u25 a1 u32 a3 u33 u26 u31 u12 a4 a2
 have u36:=t fun p=>o872 g u35 a5 p u12
 have u37:=f fun p=>o312 g p u36 u4
 have u38:=t fun p=>r20 g p u37 a1 u26 u20 u25 u32 a3 u33 a2
 have u39:=f fun p=>r21 g p u20 u25 u7 a3 u37 a1 u34
 have u40:=f fun p=>r22 g p u38 u23 a2 a0
 have u41:=t fun p=>o787 g u30 u39 p a4
 have u42:=f fun p=>o838 g u7 p u40 a3
 have u43:=f fun p=>o136 g u42 u28 p
 have u44:=t fun p=>o673 g u43 p u1 a2
 r18 g u38 u43 u25 u31 u39 a1 u41 u44 u12
private lemma r24 (g:Ctx):T g 4 6 12→F g 1 2 4→F g 7 8 12→T g 6 12 13→T g 3 6 7→F g 13 14 15→F g 11 12 15→F g 3 6 11→T g 0 9 11→F g 4 8 11→T g 3 9 12→T g 1 9 11→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1119 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=f fun p=>o356 g p a0 a3
 have u6:=f fun p=>o407 g a0 a3 p
 have u7:=f fun p=>r0 g p a5
 have u8:=t fun p=>r14 g p a5
 have u9:=t fun p=>o787 g a11 a1 p a9
 have u10:=t fun p=>o696 g u0 u2 p a6
 have u11:=t fun p=>o199 g u4 u3 p
 have u12:=f fun p=>o419 g u4 u3 p
 have u13:=t fun p=>o785 g a11 a1 u5 p
 have u14:=f fun p=>o266 g u6 a5 p
 have u15:=t fun p=>o142 g p u7 a10
 have u16:=t fun p=>o707 g u7 p u1 a5
 have u17:=t fun p=>o1003 g a0 a3 p u12
 have u18:=f fun p=>o406 g u13 p u16
 have u19:=f fun p=>o287 g p u9 u17
 have u20:=f fun p=>o332 g u8 p u17
 have u21:=t fun p=>o529 g p a7 u18 a6
 have u22:=t fun p=>o671 g a7 u18 p u14
 have u23:=t fun p=>o748 g a8 p u20 a9
 have u24:=t fun p=>o721 g u21 a4 u19 p
 have u25:=t fun p=>o1093 g u10 u22 u12 p
 have u26:=f fun p=>o357 g u24 p u3
 have u27:=f fun p=>o428 g u11 p u25
 have u28:=t fun p=>o897 g u15 p u26 u2
 have u29:=t fun p=>o1002 g a0 a3 p u27
 o292 g u23 u28 u29
private lemma r25 (g:Ctx):T g 4 6 11→F g 1 2 4→F g 11 12 15→F g 4 6 12→F g 2 5 8→F g 5 8 11→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 _a6=>
 have u0:=f fun p=>o171 g a0 p a3
 have u1:=f fun p=>o845 g p a0 a4 a5
 have u2:=f fun p=>o1021 g a0 p u0 a2
 have u3:=t fun p=>o587 g a1 u1 a3 p
 o225 g u2 a2 u3
private lemma r26 (g:Ctx):F g 1 2 4→F g 2 5 8→T g 1 9 11→F g 11 12 15→T g 4 6 8→F g 5 8 11→F g 7 8 12→T g 6 12 13→T g 3 6 7→F g 13 14 15→T g 0 9 11→F g 4 8 11→T g 3 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>o1121 g p
 have u2:=t fun p=>o1123 g p
 have u3:=f fun p=>r0 g p a9
 have u4:=t fun p=>r7 g p a9
 have u5:=t fun p=>r14 g p a9
 have u6:=f fun p=>o419 g u2 u1 p
 have u7:=t fun p=>o707 g u3 p u0 a9
 have u8:=f fun p=>o838 g u4 p a1 a5
 have u9:=f fun p=>o329 g u5 p a4
 have u10:=f fun p=>r24 g p a0 a6 a7 a8 a9 a3 u8 a10 a11 a12 a2
 have u11:=f fun p=>r25 g p a0 a3 u10 a1 a5 u7
 have u12:=t fun p=>o655 g u9 u11 p a3
 have u13:=t fun p=>o785 g a2 a0 p u11
 have u14:=t fun p=>o1052 g u12 u7 p u6
 o353 g u13 a4 u14
private lemma r27 (g:Ctx):F g 2 5 8→F g 11 12 15→F g 13 14 15→F g 6 7 10→T g 1 9 11→F g 5 8 11→F g 7 8 12→T g 3 6 7→T g 0 9 11→F g 4 8 11→F g 9 12 15→F g 11 13 14→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r0 g p a2
 have u9:=t fun p=>r7 g p a2
 have u10:=t fun p=>r14 g p a2
 have u11:=t fun p=>r16 g p a2
 have u12:=t fun p=>o642 g a0 a5 p a1
 have u13:=t fun p=>o790 g a4 p a0 a5
 have u14:=f fun p=>o841 g p a12 a0 a5
 have u15:=t fun p=>o1038 g u3 u0 u1 p
 have u16:=t fun p=>o199 g u7 u6 p
 have u17:=f fun p=>o399 g p u7 u6
 have u18:=f fun p=>o419 g u7 u6 p
 have u19:=t fun p=>o707 g u8 p u2 a2
 have u20:=f fun p=>o838 g u9 p a0 a5
 have u21:=t fun p=>o984 g u11 p u0 u5
 have u22:=f fun p=>o1039 g p u12 u0 a6
 have u23:=t fun p=>o23 g u4 p u13
 have u24:=t fun p=>o572 g u4 u14 p a10
 have u25:=f fun p=>o204 g p u15 a5
 have u26:=t fun p=>o198 g u16 u6 p
 have u27:=t fun p=>o821 g u9 a7 p u17
 have u28:=t fun p=>o672 g u20 p a11 a2
 have u29:=f fun p=>o328 g u10 p u21
 have u30:=f fun p=>o315 g u23 p u26
 have u31:=t fun p=>o223 g u28 u19 p
 have u32:=t fun p=>o895 g a12 u29 p u22
 have u33:=t fun p=>r26 g p a0 a4 a1 u32 a5 a6 u31 a7 a2 a8 a9 u24
 have u34:=f fun p=>o268 g p u33 u27
 have u35:=t fun p=>o464 g u34 u4 u14 p
 have u36:=t fun p=>o969 g u35 u30 u25 p
 have u37:=t fun p=>o970 g u35 u20 p a1
 have u38:=t fun p=>o1106 g u36 u18 p a2
 have u39:=t fun p=>o1051 g u37 u19 a3 p
 o428 g u16 u39 u38
private lemma r28 (g:Ctx):T g 3 6 7→T g 3 12 13→F g 6 7 10→F g 9 11 13→T g 8 11 12→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>r0 g p a5
 have u8:=t fun p=>r7 g p a5
 have u9:=f fun p=>o267 g u1 a5 p
 have u10:=f fun p=>o218 g u0 u2 p
 have u11:=t fun p=>o199 g u6 u4 p
 have u12:=f fun p=>o364 g p u6 u4
 have u13:=t fun p=>o234 g p u7 a4
 have u14:=t fun p=>o707 g u7 p u1 a5
 have u15:=t fun p=>o71 g u8 a0 p
 have u16:=f fun p=>o266 g u9 a5 p
 have u17:=t fun p=>o198 g u11 u4 p
 have u18:=t fun p=>o241 g a4 u14 p
 have u19:=f fun p=>o409 g p a4 u14
 have u20:=f fun p=>o436 g p a4 u14
 have u21:=f fun p=>o345 g u15 p u4
 have u22:=t fun p=>o240 g u18 u14 p
 have u23:=t fun p=>r17 g p u20 a5 u13
 have u24:=f fun p=>o422 g u6 p u22
 have u25:=t fun p=>o675 g u21 u24 p u16
 have u26:=f fun p=>r23 g p a0 a5 u20 u19 a1 u24 u23
 have u27:=t fun p=>o242 g a4 u25 p
 have u28:=f fun p=>o1097 g u13 p u26 a5
 have u29:=f fun p=>o1100 g a4 p u26 a5
 have u30:=f fun p=>o243 g u27 p u26
 have u31:=t fun p=>o547 g p a3 u30 a5
 have u32:=t fun p=>o625 g p a3 u30 a5
 have u33:=t fun p=>o679 g p a3 u30 a5
 have u34:=t fun p=>r27 g p u29 a5 a2 u32 u20 u24 a0 u31 u19 u28 u30 u33
 have u35:=f fun p=>o288 g p u34 u17
 have u36:=t fun p=>o520 g u35 u5 u3 p
 have u37:=t fun p=>o746 g u31 u35 u12 p
 have u38:=t fun p=>o1084 g u36 u10 p u29
 o431 g u37 u38 u14
private lemma r29 (g:Ctx):T g 3 12 13→F g 9 11 13→F g 6 7 10→F g 13 14 15→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1121 g p
 have u3:=t fun p=>o1123 g p
 have u4:=f fun p=>r28 g p a0 a2 a1 a4 a3
 have u5:=t fun p=>o199 g u3 u2 p
 have u6:=f fun p=>o419 g u3 u2 p
 have u7:=t fun p=>o665 g u4 u0 u1 p
 have u8:=t fun p=>o943 g a0 u4 a2 p
 have u9:=t fun p=>o1106 g u7 u6 p a3
 o428 g u5 u8 u9
private lemma r30 (g:Ctx):T g 2 5 8→T g 0 3 12→F g 7 8 12→F g 13 14 15→T g 1 3 7→False:=
 fun a0 a1 a2 a3 _a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1120 g p
 have u3:=t fun p=>o1121 g p
 have u4:=f fun p=>o1122 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>r7 g p a3
 have u7:=t fun p=>o199 g u5 u3 p
 have u8:=f fun p=>o364 g p u5 u3
 have u9:=t fun p=>o198 g u7 u3 p
 have u10:=f fun p=>o288 g p a0 u9
 have u11:=t fun p=>o520 g u10 u4 u2 p
 have u12:=f fun p=>o738 g p u10 u4 u2
 have u13:=t fun p=>o1087 g u11 p u1 a3
 have u14:=t fun p=>o14 g u12 p a1
 have u15:=f fun p=>o344 g u6 p u13
 have u16:=t fun p=>o923 g u14 p u0 a2
 have u17:=t fun p=>o12 g p u15 a1
 o722 g u17 u16 u10 u8
private lemma r31 (g:Ctx):T g 3 9 12→T g 3 6 7→T g 6 12 13→F g 6 7 10→T g 8 11 12→F g 13 14 15→F g 2 5 8→F g 3 9 15→T g 1 3 11→T g 0 3 11→T g 1 3 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 _a8 a9 a10=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=f fun p=>r0 g p a5
 have u7:=t fun p=>r7 g p a5
 have u8:=t fun p=>r13 g a4 p a5
 have u9:=t fun p=>r16 g p a5
 have u10:=t fun p=>o47 g a10 a0 p
 have u11:=f fun p=>o218 g u0 u3 p
 have u12:=t fun p=>o1056 g a2 u0 u3 p
 have u13:=t fun p=>o199 g u5 u4 p
 have u14:=f fun p=>o399 g p u5 u4
 have u15:=f fun p=>o419 g u5 u4 p
 have u16:=t fun p=>o142 g p u6 a0
 have u17:=t fun p=>o707 g u6 p u1 a5
 have u18:=f fun p=>o344 g u7 p a2
 have u19:=t fun p=>o984 g u9 p u0 u3
 have u20:=t fun p=>o51 g p u6 u10
 have u21:=f fun p=>o217 g u11 u3 p
 have u22:=t fun p=>o821 g u7 a1 p u14
 have u23:=t fun p=>o13 g a9 u16 p
 have u24:=t fun p=>o240 g u12 u17 p
 have u25:=f fun p=>o409 g p a4 u17
 have u26:=f fun p=>o436 g p a4 u17
 have u27:=t fun p=>o43 g p u18 a10
 have u28:=f fun p=>o328 g u8 p u19
 have u29:=f fun p=>o422 g u5 p u24
 have u30:=f fun p=>o841 g p u16 a6 u26
 have u31:=t fun p=>o895 g u16 u28 p u21
 have u32:=t fun p=>o464 g p u2 u30 a7
 have u33:=f fun p=>o268 g u32 p u22
 have u34:=t fun p=>o764 g u27 a1 u33 p
 have u35:=t fun p=>r26 g u33 a6 u20 p u31 u26 u29 a2 a1 a5 u23 u25 a0
 have u36:=f fun p=>o357 g u34 p u4
 have u37:=t fun p=>o1099 g a4 u35 u15 p
 have u38:=t fun p=>o1100 g a4 u35 p a5
 have u39:=f fun p=>o429 g u13 p u37
 have u40:=f fun p=>o424 g u5 p u38
 have u41:=f fun p=>o1051 g p u17 a3 u39
 have u42:=f fun p=>o1001 g p a2 u36 u40
 have u43:=t fun p=>o920 g a0 u28 p u41
 have u44:=t fun p=>o802 g a10 u33 p u42
 o845 g u44 u43 a6 u26
private lemma r32 (g:Ctx):F g 3 9 12→F g 9 11 13→T g 8 11 14→F g 13 14 15→F g 2 5 8→F g 5 8 11→T g 6 9 12→T g 2 3 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=t fun p=>o1123 g p
 have u3:=t fun p=>o78 g p a0 a7
 have u4:=t fun p=>o680 g a0 p u1 a3
 have u5:=f fun p=>o841 g u3 p a4 a5
 have u6:=t fun p=>o1048 g a6 u4 u0 p
 have u7:=t fun p=>o679 g u5 a1 p a3
 have u8:=f fun p=>o424 g u2 u6 p
 o243 g a2 u7 u8
private lemma r33 (g:Ctx):F g 9 11 13→F g 6 7 10→T g 8 11 12→F g 13 14 15→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>r0 g p a3
 have u8:=t fun p=>r7 g p a3
 have u9:=f fun p=>r29 g p a0 a1 a3 a2
 have u10:=f fun p=>o267 g u1 a3 p
 have u11:=t fun p=>o199 g u6 u4 p
 have u12:=f fun p=>o418 g u6 u4 p
 have u13:=t fun p=>o707 g u7 p u1 a3
 have u14:=t fun p=>o534 g p u9 u1 a3
 have u15:=t fun p=>o575 g u2 p u9 u1
 have u16:=t fun p=>o612 g p u9 u1 a3
 have u17:=f fun p=>o972 g p u9 u1 a3
 have u18:=f fun p=>o266 g u10 a3 p
 have u19:=t fun p=>o706 g u12 p u1 a3
 have u20:=f fun p=>o148 g p u13 u9
 have u21:=t fun p=>o241 g a2 u13 p
 have u22:=f fun p=>o325 g p a2 u13
 have u23:=f fun p=>o436 g p a2 u13
 have u24:=t fun p=>o867 g u15 u5 u3 p
 have u25:=f fun p=>o426 g u11 p u19
 have u26:=f fun p=>o149 g p u13 u20
 have u27:=t fun p=>o240 g u21 u13 p
 have u28:=t fun p=>o869 g u15 p a1 u25
 have u29:=t fun p=>o15 g p u26 u14
 have u30:=t fun p=>o48 g p u26 u16
 have u31:=f fun p=>o422 g u6 p u27
 have u32:=t fun p=>o70 g u8 u28 p
 have u33:=t fun p=>o45 g p u22 u30
 have u34:=t fun p=>o700 g u0 u31 p u18
 have u35:=f fun p=>o345 g u32 p u4
 have u36:=t fun p=>o242 g a2 u34 p
 have u37:=t fun p=>o44 g p u35 u33
 have u38:=f fun p=>r30 g p u14 u31 a3 u37
 have u39:=f fun p=>o838 g u8 p u38 u23
 have u40:=t fun p=>r32 g p a0 u36 a3 u38 u23 u24 u15
 have u41:=f fun p=>o136 g u39 u26 p
 have u42:=t fun p=>o923 g u40 p u0 u31
 have u43:=t fun p=>o673 g u41 p u1 a3
 r31 g u40 u42 u43 a1 a2 a3 u38 u17 u30 u29 u16
private lemma r34 (g:Ctx):F g 6 7 10→T g 8 11 12→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=f fun p=>r0 g p a2
 have u7:=t fun p=>r7 g p a2
 have u8:=t fun p=>r16 g p a2
 have u9:=t fun p=>r33 g p a0 a1 a2
 have u10:=f fun p=>o215 g u0 u1 p
 have u11:=f fun p=>o267 g u2 a2 p
 have u12:=t fun p=>o1038 g u3 u0 u1 p
 have u13:=t fun p=>o199 g u5 u4 p
 have u14:=f fun p=>o364 g p u5 u4
 have u15:=f fun p=>o419 g u5 u4 p
 have u16:=t fun p=>o234 g p u6 a1
 have u17:=t fun p=>o707 g u6 p u2 a2
 have u18:=t fun p=>o246 g u6 p u9
 have u19:=f fun p=>o410 g u8 u9 p
 have u20:=t fun p=>o1045 g u3 u9 u0 p
 have u21:=t fun p=>o1046 g u3 u9 a0 p
 have u22:=f fun p=>o214 g u10 u1 p
 have u23:=f fun p=>o266 g u11 a2 p
 have u24:=t fun p=>o236 g u12 u9 p
 have u25:=t fun p=>o198 g u13 u4 p
 have u26:=t fun p=>o1047 g u3 u9 p u15
 have u27:=f fun p=>o409 g p a1 u17
 have u28:=f fun p=>o436 g p a1 u17
 have u29:=f fun p=>o424 g u5 u20 p
 have u30:=f fun p=>o428 g u13 u21 p
 have u31:=t fun p=>o237 g u24 u18 p
 have u32:=f fun p=>o340 g u7 p u26
 have u33:=f fun p=>o1097 g u16 p u29 a2
 have u34:=f fun p=>o1100 g a1 p u29 a2
 have u35:=f fun p=>o1093 g a1 p u15 u30
 have u36:=f fun p=>o1106 g p u15 u30 a2
 have u37:=f fun p=>o422 g u5 p u31
 have u38:=t fun p=>o546 g p u6 u35 u23
 have u39:=t fun p=>o624 g p u6 u35 u23
 have u40:=t fun p=>o678 g p u6 u35 u23
 have u41:=t fun p=>o528 g p u32 u22 u36
 have u42:=t fun p=>o665 g p u0 u1 u36
 have u43:=t fun p=>o722 g u41 u42 p u14
 have u44:=t fun p=>r27 g p u34 a2 a0 u39 u28 u37 u42 u38 u27 u33 u19 u40
 o288 g u43 u44 u25
private lemma r35 (g:Ctx):T g 8 11 12→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=f fun p=>r0 g p a1
 have u11:=t fun p=>r7 g p a1
 have u12:=t fun p=>r16 g p a1
 have u13:=t fun p=>r34 g p a0 a1
 have u14:=f fun p=>o190 g u2 p u6
 have u15:=f fun p=>o96 g u8 u6 p
 have u16:=f fun p=>o399 g p u9 u7
 have u17:=t fun p=>o234 g p u10 a0
 have u18:=t fun p=>o707 g u10 p u3 a1
 have u19:=t fun p=>o984 g u12 p u0 u5
 have u20:=f fun p=>o337 g u11 p u13
 have u21:=f fun p=>o397 g p u2 u13
 have u22:=f fun p=>o95 g u15 u6 p
 have u23:=f fun p=>o157 g u16 u14 p
 have u24:=f fun p=>o436 g p a0 u18
 have u25:=f fun p=>o351 g p u19 u13
 have u26:=f fun p=>o898 g p u20 u0 u5
 have u27:=f fun p=>o152 g u23 u6 p
 have u28:=t fun p=>r17 g p u24 a1 u17
 have u29:=f fun p=>o142 g u26 u10 p
 have u30:=t fun p=>o568 g u4 p u26 u10
 have u31:=t fun p=>o680 g u29 p u3 a1
 have u32:=t fun p=>o826 g u30 p u21 u6
 have u33:=t fun p=>o830 g u30 p u0 u1
 have u34:=t fun p=>o1048 g u28 u31 u0 p
 have u35:=f fun p=>o310 g p u33 u13
 have u36:=f fun p=>o424 g u9 u34 p
 have u37:=f fun p=>o1100 g a0 p u36 a1
 have u38:=t fun p=>o531 g p u26 u10 u37
 have u39:=t fun p=>o608 g p u26 u10 u37
 have u40:=t fun p=>o734 g u38 p u35 u22
 have u41:=t fun p=>o770 g u39 p u25 u27
 o268 g u40 u41 u32
private lemma r36 (g:Ctx):T g 3 12 15→F g 3 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r7 g p a2
 have u10:=f fun p=>r35 g p a2
 have u11:=t fun p=>o977 g a0 p u2 a2
 have u12:=t fun p=>o199 g u8 u6 p
 have u13:=f fun p=>o419 g u8 u6 p
 have u14:=f fun p=>o420 g u8 u6 p
 have u15:=f fun p=>o65 g u9 p u7
 have u16:=t fun p=>o666 g p u0 u4 u10
 have u17:=t fun p=>o940 g u11 u15 u5 p
 have u18:=t fun p=>o973 g a0 u15 u5 p
 have u19:=f fun p=>o337 g u9 u16 p
 have u20:=t fun p=>o1053 g u17 u0 u4 p
 have u21:=t fun p=>o1082 g u18 u0 u1 p
 have u22:=t fun p=>o1106 g u21 u13 p a2
 have u23:=f fun p=>o428 g u12 p u22
 have u24:=f fun p=>o1046 g u3 p u19 u23
 have u25:=f fun p=>o145 g a1 u24 p
 have u26:=t fun p=>o974 g a0 a1 u24 p
 have u27:=t fun p=>o976 g a0 u25 p a2
 have u28:=t fun p=>o1102 g u20 u26 u14 p
 have u29:=t fun p=>o1060 g u17 u27 u19 p
 o430 g u12 u29 u28
private lemma r37 (g:Ctx):T g 2 4 6→T g 3 12 13→F g 3 4 6→T g 11 13 14→F g 2 5 8→F g 5 8 11→T g 4 6 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1121 g p
 have u1:=t fun p=>o1123 g p
 have u2:=f fun p=>o845 g a0 p a4 a5
 have u3:=f fun p=>o353 g a0 a6 p
 have u4:=f fun p=>o420 g u1 u0 p
 have u5:=t fun p=>o938 g a1 a2 u2 p
 o1062 g u5 a3 u3 u4
private lemma r38 (g:Ctx):F g 13 14 15→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r7 g p a0
 have u12:=t fun p=>r14 g p a0
 have u13:=t fun p=>r16 g p a0
 have u14:=f fun p=>r35 g p a0
 have u15:=f fun p=>o218 g u0 u6 p
 have u16:=f fun p=>o190 g u2 p u7
 have u17:=t fun p=>o199 g u10 u8 p
 have u18:=f fun p=>o399 g p u10 u8
 have u19:=f fun p=>o419 g u10 u8 p
 have u20:=f fun p=>o65 g u11 p u9
 have u21:=f fun p=>o341 g u11 p u4
 have u22:=t fun p=>o984 g u13 p u0 u6
 have u23:=t fun p=>o666 g p u0 u6 u14
 have u24:=f fun p=>o1043 g p u0 u6 u14
 have u25:=f fun p=>o217 g u15 u6 p
 have u26:=t fun p=>o198 g u17 u8 p
 have u27:=f fun p=>o157 g u18 u16 p
 have u28:=f fun p=>o328 g u12 p u22
 have u29:=f fun p=>o283 g p u11 u23
 have u30:=f fun p=>o337 g u11 u23 p
 have u31:=t fun p=>o821 g u11 u23 p u18
 have u32:=f fun p=>o135 g u21 u24 p
 have u33:=t fun p=>o517 g p u9 u7 u24
 have u34:=t fun p=>o639 g u9 u7 u24 p
 have u35:=f fun p=>o867 g p u9 u7 u24
 have u36:=f fun p=>o922 g p u20 u7 u24
 have u37:=f fun p=>o152 g u27 u7 p
 have u38:=t fun p=>o651 g u28 p u25 u14
 have u39:=t fun p=>o673 g u32 p u3 a0
 have u40:=f fun p=>o288 g u33 p u26
 have u41:=t fun p=>o514 g u29 u35 p u3
 have u42:=t fun p=>o1055 g u39 u0 u1 p
 have u43:=t fun p=>o1056 g u39 u0 u6 p
 have u44:=f fun p=>o232 g u42 p u19
 have u45:=t fun p=>o1110 g u34 u44 p a0
 have u46:=f fun p=>o428 g u17 p u45
 have u47:=f fun p=>o1046 g u4 p u30 u46
 have u48:=t fun p=>o1111 g u34 u47 p a0
 have u49:=f fun p=>o438 g p u43 u48
 have u50:=f fun p=>r37 g p u41 u28 u48 u40 u49 u38
 have u51:=t fun p=>o582 g p u50 u37 u24
 have u52:=f fun p=>o268 g p u51 u31
 have u53:=t fun p=>o461 g u52 u5 p u36
 have u54:=t fun p=>o466 g u52 u5 u35 p
 have u55:=f fun p=>o841 g u53 p u40 u49
 r36 g u54 u55 a0
private lemma r39 (g:Ctx):F g 8 11 12→F g 2 4 6→F g 9 11 13→F g 5 8 11→F g 3 9 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=f fun p=>o868 g p a5 a3 a0
 have u11:=t fun p=>o569 g u3 p a4 a2
 have u12:=f fun p=>o1043 g p u0 u4 a0
 have u13:=f fun p=>o190 g u1 p u5
 have u14:=f fun p=>o399 g p u8 u6
 have u15:=f fun p=>o195 g u5 u12 p
 have u16:=f fun p=>o157 g u14 u13 p
 have u17:=t fun p=>o827 g u11 p u14 u13
 have u18:=t fun p=>o641 g u7 u15 p u2
 have u19:=f fun p=>o152 g u16 u5 p
 have u20:=t fun p=>o1056 g u18 u0 u4 p
 have u21:=t fun p=>o582 g p a1 u19 u12
 have u22:=f fun p=>o455 g u20 p u9
 have u23:=f fun p=>o268 g p u21 u17
 have u24:=f fun p=>o968 g p a4 a2 u22
 o465 g u23 u3 u10 u24
private lemma r40 (g:Ctx):T g 7 10 13→F g 7 8 12→F g 2 7 8→F g 0 1 2→F g 3 9 11→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1117 g p
 have u2:=f fun p=>o1118 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=t fun p=>r38 g p
 have u6:=f fun p=>o1040 g u1 p u0 a1
 have u7:=t fun p=>o199 g u4 u3 p
 have u8:=f fun p=>o419 g u4 u3 p
 have u9:=f fun p=>o450 g a0 p u5
 have u10:=f fun p=>o429 g u7 a0 p
 have u11:=f fun p=>o1093 g a5 p u8 u9
 have u12:=f fun p=>o1099 g a5 p u8 u10
 have u13:=t fun p=>o678 g a4 u6 u11 p
 have u14:=f fun p=>o978 g p a4 u6 u12
 have u15:=f fun p=>o1105 g p u13 u8 u10
 have u16:=t fun p=>o467 g a3 u2 p u14
 o885 g u16 a2 a1 u15
private lemma r41 (g:Ctx):F g 7 8 12→F g 4 5 10→F g 6 7 10→F g 2 6 11→F g 11 13 14→F g 2 4 6→F g 0 1 2→T g 2 3 12→F g 2 7 8→F g 3 9 11→T g 8 11 12→T g 2 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=f fun p=>r40 g p a0 a8 a6 a9 a10
 have u11:=f fun p=>o857 g a11 p a8 a0
 have u12:=f fun p=>o1040 g u3 p u0 a0
 have u13:=f fun p=>o190 g u1 p u5
 have u14:=t fun p=>o867 g a7 u7 u5 p
 have u15:=f fun p=>o399 g p u8 u6
 have u16:=t fun p=>o677 g a9 u12 p u2
 have u17:=f fun p=>o1049 g u14 p a2 u10
 have u18:=f fun p=>o157 g u15 u13 p
 have u19:=f fun p=>o453 g a10 u16 p
 have u20:=f fun p=>o1051 g p u16 a2 u10
 have u21:=f fun p=>o152 g u18 u5 p
 have u22:=f fun p=>o980 g p u11 u17 u19
 have u23:=t fun p=>o866 g a7 a5 p u20
 have u24:=t fun p=>o467 g a6 u4 p u22
 have u25:=t fun p=>o880 g u24 a5 u21 p
 have u26:=t fun p=>o884 g u24 a3 p a4
 have u27:=t fun p=>o1067 g u25 a2 u10 p
 have u28:=t fun p=>o998 g u23 u26 a1 p
 o445 g u28 u27 u9
private lemma r42 (g:Ctx):F g 11 13 14→F g 2 4 6→F g 9 11 13→F g 6 7 10→F g 3 9 11→T g 8 11 12→F g 5 8 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>o532 g p a4 a2 a0
 have u12:=t fun p=>o609 g p a4 a2 a0
 have u13:=t fun p=>o627 g p a4 a2 a0
 have u14:=f fun p=>o968 g p a4 a2 a0
 have u15:=t fun p=>o692 g u0 u1 p a2
 have u16:=t fun p=>o697 g u0 u6 p a0
 have u17:=f fun p=>o190 g u2 p u7
 have u18:=f fun p=>o96 g u9 u7 p
 have u19:=t fun p=>o199 g u10 u8 p
 have u20:=f fun p=>o323 g p u10 u8
 have u21:=f fun p=>o399 g p u10 u8
 have u22:=f fun p=>o418 g u10 u8 p
 have u23:=f fun p=>o204 g p u15 a6
 have u24:=f fun p=>o95 g u18 u7 p
 have u25:=f fun p=>o98 g u18 u17 p
 have u26:=t fun p=>o198 g u19 u8 p
 have u27:=t fun p=>o736 g u11 p u20 u17
 have u28:=f fun p=>o157 g u21 u17 p
 have u29:=t fun p=>o827 g u13 p u21 u17
 have u30:=f fun p=>o86 g a1 u24 p
 have u31:=f fun p=>o279 g u27 p u26
 have u32:=f fun p=>o152 g u28 u7 p
 have u33:=f fun p=>o160 g u28 u23 p
 have u34:=t fun p=>o637 g u30 p a2 a0
 have u35:=t fun p=>o737 g u11 p a1 u32
 have u36:=t fun p=>o770 g u12 p a1 u32
 have u37:=f fun p=>o285 g u35 u29 p
 have u38:=f fun p=>o268 g p u36 u29
 have u39:=t fun p=>o465 g u38 u5 p u14
 have u40:=t fun p=>o734 g u11 u38 p u24
 have u41:=t fun p=>o735 g u11 u38 p u25
 have u42:=f fun p=>o779 g u40 p u31 a6
 have u43:=f fun p=>o312 g u41 p u8
 have u44:=t fun p=>r41 g p u37 a3 u42 a0 a1 u38 u39 u43 a4 a5 u13
 have u45:=f fun p=>o422 g u10 u44 p
 have u46:=f fun p=>o240 g u16 p u45
 have u47:=t fun p=>o677 g a4 p u46 u3
 have u48:=t fun p=>o993 g u34 u47 p u22
 have u49:=t fun p=>o1041 g u4 u47 a3 p
 have u50:=f fun p=>o287 g u35 p u48
 have u51:=f fun p=>o426 g u19 u49 p
 have u52:=f fun p=>o427 g u19 u49 p
 have u53:=f fun p=>o1095 g p u22 u51 u3
 have u54:=f fun p=>o1101 g u16 p u22 u52
 have u55:=f fun p=>o881 g p u50 u33 u53
 have u56:=f fun p=>o979 g p a4 a2 u54
 o467 g u38 u5 u55 u56
private lemma r43 (g:Ctx):F g 2 4 6→F g 9 11 13→F g 6 7 10→F g 3 9 11→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>r38 g p
 have u2:=t fun p=>r39 g p a0 a1 a4 a3 a5
 have u3:=t fun p=>r42 g p a0 a1 a2 a3 u2 a4
 have u4:=t fun p=>o261 g p u0 u3
 have u5:=f fun p=>o455 g p u3 u1
 have u6:=t fun p=>o1094 g u2 u4 p u0
 o239 g u2 u6 u5
private lemma r44 (g:Ctx):T g 11 13 14→T g 8 11 12→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>r38 g p
 have u2:=t fun p=>o261 g p u0 a0
 have u3:=f fun p=>o455 g p a0 u1
 have u4:=t fun p=>o1094 g a1 u2 p u0
 o239 g a1 u4 u3
private lemma r45 (g:Ctx):F g 0 1 2→T g 0 3 9→T g 2 4 6→F g 5 8 11→F g 2 5 8→F g 11 13 14→F g 9 11 13→F g 3 4 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=f fun p=>o1122 g p
 have u5:=t fun p=>o458 g a0 u1 p a7
 have u6:=f fun p=>o823 g u5 p u4 u3
 have u7:=t fun p=>o661 g u6 p a6 a5
 have u8:=f fun p=>o848 g p u7 a4 a3
 have u9:=t fun p=>o984 g u7 p u0 u2
 have u10:=t fun p=>o733 g a1 a0 p u8
 o305 g u10 a2 u9
private lemma r46 (g:Ctx):T g 11 12 14→T g 11 12 13→F g 9 11 13→F g 5 8 11→F g 2 5 8→F g 1 2 4→F g 4 6 11→F g 2 5 10→F g 6 7 10→F g 1 2 6→F g 3 4 14→F g 3 12 14→F g 0 1 3→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=t fun p=>o1117 g p
 have u1:=t fun p=>o1121 g p
 have u2:=t fun p=>o1123 g p
 have u3:=t fun p=>r38 g p
 have u4:=f fun p=>o453 g a13 a1 p
 have u5:=f fun p=>o454 g a13 a0 p
 have u6:=f fun p=>r44 g p a13
 have u7:=f fun p=>o850 g p u0 a4 a3
 have u8:=t fun p=>o199 g u2 u1 p
 have u9:=f fun p=>o419 g u2 u1 p
 have u10:=t fun p=>o488 g a12 p a11 u5
 have u11:=t fun p=>o1093 g a13 a0 u9 p
 have u12:=t fun p=>o803 g u10 a9 u7 p
 have u13:=f fun p=>o428 g u8 p u11
 have u14:=f fun p=>o445 g p u11 u3
 have u15:=f fun p=>o1049 g u12 p a8 u13
 have u16:=f fun p=>o1051 g p a1 a8 u13
 have u17:=f fun p=>o255 g u15 u4 p
 have u18:=t fun p=>o804 g u10 a9 p u16
 have u19:=f fun p=>o256 g u17 u5 p
 have u20:=f fun p=>o876 g u18 p a7 u14
 have u21:=f fun p=>o1014 g p a6 u20 u6
 have u22:=f fun p=>o186 g u21 u19 p
 have u23:=t fun p=>o591 g a5 p u21 u19
 have u24:=f fun p=>o185 g u22 u19 p
 have u25:=f fun p=>o848 g u23 p a4 a3
 have u26:=t fun p=>o482 g a12 p a10 u24
 have u27:=t fun p=>o661 g p u25 a2 u6
 o768 g u26 u27 a9 u7
private lemma r47 (g:Ctx):F g 4 9 11→T g 6 9 12→F g 12 13 15→F g 9 11 13→F g 5 8 11→F g 4 5 8→F g 0 2 3→F g 3 4 14→F g 9 11 12→F g 11 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1120 g p
 have u2:=f fun p=>o1122 g p
 have u3:=t fun p=>o1123 g p
 have u4:=f fun p=>o182 g a0 a8 p
 have u5:=t fun p=>o659 g p a0 a8 a9
 have u6:=f fun p=>o823 g p u5 u2 u1
 have u7:=t fun p=>o507 g a6 u6 a7 p
 have u8:=t fun p=>o1030 g u7 a5 a4 p
 have u9:=t fun p=>o1032 g u7 a0 a3 p
 have u10:=t fun p=>o1033 g u7 u4 p a2
 have u11:=t fun p=>o244 g u8 u9 p
 have u12:=t fun p=>o1048 g a1 u10 u0 p
 o425 g u3 u12 u11
private lemma r48 (g:Ctx):T g 8 12 13→T g 8 11 12→F g 5 8 11→F g 9 11 13→F g 3 9 11→F g 2 5 8→F g 6 7 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=f fun p=>r44 g p a1
 have u12:=f fun p=>o145 g a4 a3 p
 have u13:=t fun p=>r43 g p a3 a6 a4 a2 a5
 have u14:=t fun p=>o569 g u5 p a4 a3
 have u15:=f fun p=>o190 g u2 p u7
 have u16:=t fun p=>o189 g u2 u10 p
 have u17:=t fun p=>o199 g u10 u8 p
 have u18:=f fun p=>o302 g p u10 u8
 have u19:=f fun p=>o419 g u10 u8 p
 have u20:=f fun p=>o422 g u10 p a0
 have u21:=f fun p=>o251 g a3 u11 p
 have u22:=t fun p=>o532 g p a4 a3 u11
 have u23:=t fun p=>o609 g p a4 a3 u11
 have u24:=f fun p=>o948 g p a4 a3 u11
 have u25:=f fun p=>o968 g p a4 a3 u11
 have u26:=f fun p=>o144 g u12 a3 p
 have u27:=t fun p=>o79 g p u9 u13
 have u28:=f fun p=>o845 g u13 p a5 a2
 have u29:=t fun p=>o830 g u14 p u0 u1
 have u30:=f fun p=>o414 g u16 p a0
 have u31:=t fun p=>o198 g u17 u8 p
 have u32:=f fun p=>o17 g p u2 u18
 have u33:=f fun p=>o728 g p u14 u18 u15
 have u34:=f fun p=>o1040 g u4 p u0 u20
 have u35:=f fun p=>o725 g p u23 u18 u15
 have u36:=t fun p=>o771 g u23 p u9 u7
 have u37:=t fun p=>r45 g p u22 u13 a2 a5 u11 a3 u24
 have u38:=f fun p=>o349 g u27 p u31
 have u39:=t fun p=>o677 g a4 u34 p u3
 have u40:=t fun p=>o487 g u35 p u26 u11
 have u41:=f fun p=>o268 g u37 p u27
 have u42:=f fun p=>o271 g u37 u36 p
 have u43:=f fun p=>o272 g u37 p u29
 have u44:=f fun p=>o453 g a1 u39 p
 have u45:=f fun p=>r46 g p u39 a3 a2 a5 u41 u28 u42 a6 u43 u24 u25 u35 a1
 have u46:=f fun p=>o248 g u21 u45 p
 have u47:=t fun p=>o678 g a4 u34 u45 p
 have u48:=t fun p=>o538 g u32 u7 p u46
 have u49:=t fun p=>r47 g p u48 u44 a3 a2 u38 u33 u24 u34 u45
 have u50:=f fun p=>o120 g p u49 a4
 have u51:=t fun p=>o984 g u49 p u0 u6
 have u52:=t fun p=>o42 g p u50 u40
 have u53:=f fun p=>o314 g u52 p u51
 have u54:=t fun p=>o654 g u53 u28 p u45
 have u55:=t fun p=>o1051 g u54 u39 a6 p
 have u56:=t fun p=>o1052 g u54 u39 p u19
 have u57:=f fun p=>o429 g u17 u55 p
 have u58:=f fun p=>o353 g u13 p u56
 have u59:=f fun p=>o1105 g p u47 u19 u57
 o653 g u53 u58 u30 u59
private lemma r49 (g:Ctx):T g 8 11 12→F g 9 11 13→F g 6 7 10→F g 3 9 11→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r44 g p a0
 have u9:=t fun p=>r43 g p a1 a2 a3 a4 a5
 have u10:=f fun p=>r48 g p a0 a4 a1 a3 a5 a2
 have u11:=f fun p=>o215 g u0 u1 p
 have u12:=f fun p=>o190 g u2 p u5
 have u13:=t fun p=>o199 g u7 u6 p
 have u14:=f fun p=>o302 g p u7 u6
 have u15:=f fun p=>o418 g u7 u6 p
 have u16:=t fun p=>o532 g p a3 a1 u8
 have u17:=t fun p=>o609 g p a3 a1 u8
 have u18:=t fun p=>o643 g a5 a4 p u8
 have u19:=f fun p=>o948 g p a3 a1 u8
 have u20:=f fun p=>o214 g u11 u1 p
 have u21:=f fun p=>o725 g p u17 u14 u12
 have u22:=f fun p=>o240 g u18 p u10
 have u23:=t fun p=>o677 g a3 p u22 u3
 have u24:=t fun p=>o1041 g u4 u23 a2 p
 have u25:=t fun p=>o1042 g u4 u23 p u15
 have u26:=f fun p=>o426 g u13 u24 p
 have u27:=f fun p=>o427 g u13 u24 p
 have u28:=f fun p=>o353 g u9 p u25
 have u29:=f fun p=>o1095 g p u15 u26 u3
 have u30:=f fun p=>o1101 g u18 p u15 u27
 have u31:=t fun p=>o650 g p u28 u20 u29
 have u32:=t fun p=>o681 g p u0 u1 u29
 have u33:=f fun p=>o291 g p u31 u32
 have u34:=f fun p=>o314 g p u31 u32
 have u35:=t fun p=>o9 g u33 p u16
 have u36:=t fun p=>o482 g u21 u34 u19 p
 have u37:=f fun p=>o299 g u35 p u23
 o1032 g u36 u37 a1 u30
private lemma r50 (g:Ctx):F g 4 9 11→F g 3 4 12→F g 0 2 3→F g 11 13 14→F g 9 11 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1120 g p
 have u1:=f fun p=>o1122 g p
 have u2:=t fun p=>o661 g p a0 a4 a3
 have u3:=f fun p=>o1020 g p a0 a4 a3
 have u4:=f fun p=>o823 g p u2 u1 u0
 o505 g a2 u4 a1 u3
private lemma r51 (g:Ctx):F g 9 11 13→F g 3 9 11→F g 5 8 11→F g 2 5 8→F g 6 7 10→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=f fun p=>o145 g a1 a0 p
 have u12:=t fun p=>r43 g p a0 a4 a1 a2 a3
 have u13:=f fun p=>r49 g p a0 a4 a1 a2 a3
 have u14:=f fun p=>o215 g u0 u1 p
 have u15:=t fun p=>o569 g u4 p a1 a0
 have u16:=f fun p=>o190 g u2 p u6
 have u17:=f fun p=>o96 g u8 u6 p
 have u18:=t fun p=>o199 g u9 u7 p
 have u19:=f fun p=>o302 g p u9 u7
 have u20:=f fun p=>o390 g p u9 u7
 have u21:=f fun p=>o421 g u9 u7 p
 have u22:=f fun p=>o144 g u11 a0 p
 have u23:=f fun p=>o845 g u12 p a3 a2
 have u24:=t fun p=>o682 g p u0 u5 u13
 have u25:=f fun p=>o868 g p a3 a2 u13
 have u26:=f fun p=>o1043 g p u0 u5 u13
 have u27:=f fun p=>o214 g u14 u1 p
 have u28:=t fun p=>o66 g p u17 u15
 have u29:=t fun p=>o198 g u18 u7 p
 have u30:=f fun p=>o728 g p u15 u19 u16
 have u31:=f fun p=>o123 g p u2 u20
 have u32:=t fun p=>o575 g u4 u25 p u3
 have u33:=t fun p=>o638 g u8 u6 u26 p
 have u34:=f fun p=>o335 g u28 p u29
 have u35:=f fun p=>o917 g p u31 u6 u26
 have u36:=t fun p=>o941 g u32 u34 a2 p
 have u37:=f fun p=>o455 g u36 p u10
 have u38:=t fun p=>o513 g u30 p u22 u37
 have u39:=f fun p=>o968 g p a1 a0 u37
 have u40:=t fun p=>r50 g p u35 u30 u37 a0
 have u41:=t fun p=>o515 g u30 u25 u39 p
 have u42:=f fun p=>o120 g p u40 a1
 have u43:=f fun p=>o451 g p u33 u41
 have u44:=t fun p=>o1109 g u33 u41 a0 p
 have u45:=t fun p=>o63 g p u42 u38
 have u46:=f fun p=>o328 g u45 p u24
 have u47:=t fun p=>o649 g u46 p u27 u43
 have u48:=t fun p=>o656 g u46 u23 p u37
 have u49:=f fun p=>o353 g u12 u47 p
 o1078 g u48 u44 u49 u21
private lemma r52 (g:Ctx):F g 8 11 12→F g 3 4 6→F g 9 11 14→F g 10 13 15→F g 9 11 12→F g 9 10 13→T g 6 8 10→F g 3 9 11→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>o594 g p a9 a8 a0
 have u9:=f fun p=>o868 g p a9 a8 a0
 have u10:=t fun p=>o568 g u2 p a7 a4
 have u11:=f fun p=>o218 g u0 u3 p
 have u12:=f fun p=>o1043 g p u0 u3 a0
 have u13:=f fun p=>o190 g u1 p u4
 have u14:=t fun p=>o199 g u7 u5 p
 have u15:=f fun p=>o302 g p u7 u5
 have u16:=f fun p=>o399 g p u7 u5
 have u17:=f fun p=>o419 g u7 u5 p
 have u18:=t fun p=>o23 g u2 p u8
 have u19:=f fun p=>o217 g u11 u3 p
 have u20:=t fun p=>o638 g u6 u4 u12 p
 have u21:=t fun p=>o198 g u14 u5 p
 have u22:=f fun p=>o728 g p u10 u15 u13
 have u23:=f fun p=>o157 g u16 u13 p
 have u24:=t fun p=>o827 g u10 p u16 u13
 have u25:=t fun p=>o651 g a1 p u19 a0
 have u26:=f fun p=>o1108 g u20 p a5 a3
 have u27:=f fun p=>o315 g u18 p u21
 have u28:=f fun p=>o152 g u23 u4 p
 have u29:=f fun p=>o353 g p u25 a6
 have u30:=t fun p=>o515 g u22 u9 p u26
 have u31:=t fun p=>o582 g p u29 u28 u12
 have u32:=t fun p=>o966 g u30 u27 a8 p
 have u33:=f fun p=>o268 g p u31 u24
 have u34:=f fun p=>o1103 g u32 p u17 a3
 have u35:=t fun p=>o466 g u33 u2 u9 p
 o975 g u35 a7 a2 u34
private lemma r53 (g:Ctx):F g 3 4 6→T g 6 8 10→F g 6 8 12→F g 7 8 12→F g 10 13 15→F g 9 11 12→F g 3 9 11→F g 10 13 14→F g 9 10 13→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>o691 g u0 u1 p a5
 have u9:=t fun p=>o568 g u3 p a6 a5
 have u10:=f fun p=>o190 g u2 p u4
 have u11:=f fun p=>o399 g p u7 u5
 have u12:=f fun p=>o419 g u7 u5 p
 have u13:=f fun p=>o157 g u11 u10 p
 have u14:=t fun p=>o827 g u9 p u11 u10
 have u15:=f fun p=>o1090 g u8 p u12 a7
 have u16:=f fun p=>o152 g u13 u4 p
 have u17:=t fun p=>r52 g p a0 u15 a4 a5 a8 a1 a6 a9 a10
 have u18:=f fun p=>o1093 g u17 p u12 a7
 have u19:=f fun p=>o1099 g u17 p u12 a4
 have u20:=t fun p=>o678 g a6 a5 u18 p
 have u21:=f fun p=>o978 g p a6 a5 u19
 have u22:=f fun p=>o1105 g p u20 u12 a4
 have u23:=t fun p=>o653 g a0 p a2 u22
 have u24:=f fun p=>o1065 g p u0 a3 u22
 have u25:=f fun p=>o353 g p u23 a1
 have u26:=f fun p=>o882 g p u6 u4 u24
 have u27:=t fun p=>o583 g p u25 u16 u24
 have u28:=t fun p=>o467 g p u3 u26 u21
 o268 g u28 u27 u14
private lemma r54 (g:Ctx):T g 8 11 12→F g 9 11 12→T g 3 4 6→F g 7 8 12→F g 10 13 15→F g 3 9 11→F g 10 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>o677 g a5 a1 p u2
 have u8:=t fun p=>o699 g u0 a3 p u2
 have u9:=f fun p=>o190 g u1 p u3
 have u10:=t fun p=>o199 g u6 u4 p
 have u11:=f fun p=>o302 g p u6 u4
 have u12:=f fun p=>o419 g u6 u4 p
 have u13:=f fun p=>o436 g p a0 u7
 have u14:=t fun p=>o198 g u10 u4 p
 have u15:=f fun p=>o17 g p u1 u11
 have u16:=f fun p=>o20 g u11 u9 p
 have u17:=f fun p=>o1093 g a0 p u12 a6
 have u18:=f fun p=>o1099 g a0 p u12 a4
 have u19:=f fun p=>o18 g u16 u3 p
 have u20:=t fun p=>o530 g p a5 a1 u17
 have u21:=t fun p=>o607 g p a5 a1 u17
 have u22:=t fun p=>o678 g a5 a1 u17 p
 have u23:=f fun p=>o947 g p a5 a1 u17
 have u24:=t fun p=>o10 g p u19 u20
 have u25:=t fun p=>o738 g u20 p u5 u3
 have u26:=f fun p=>o724 g p u21 u15 u3
 have u27:=f fun p=>o1105 g p u22 u12 a4
 have u28:=f fun p=>o288 g u25 p u14
 have u29:=t fun p=>o668 g p u0 a3 u27
 have u30:=t fun p=>o683 g p u0 a3 u27
 have u31:=f fun p=>o295 g u24 u29 p
 have u32:=f fun p=>o291 g p a2 u30
 have u33:=f fun p=>o314 g p a2 u30
 have u34:=t fun p=>r48 g u8 a0 u13 p a5 u28 u31
 have u35:=t fun p=>o9 g u32 p u20
 have u36:=t fun p=>o482 g u26 u33 u23 p
 have u37:=f fun p=>o300 g u35 p u34
 o1031 g u36 u37 a1 u18
private lemma r55 (g:Ctx):F g 3 9 11→F g 6 7 10→F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r51 g p a0 a3 a2 a1
 have u10:=f fun p=>o850 g p u3 a2 a3
 have u11:=t fun p=>o1038 g u3 u0 u1 p
 have u12:=f fun p=>o218 g u0 u5 p
 have u13:=f fun p=>o190 g u2 p u6
 have u14:=t fun p=>o189 g u2 u8 p
 have u15:=t fun p=>o199 g u8 u7 p
 have u16:=f fun p=>o390 g p u8 u7
 have u17:=f fun p=>o399 g p u8 u7
 have u18:=f fun p=>o418 g u8 u7 p
 have u19:=f fun p=>o419 g u8 u7 p
 have u20:=t fun p=>o1046 g u3 u9 a1 p
 have u21:=t fun p=>o236 g u11 u9 p
 have u22:=f fun p=>o217 g u12 u5 p
 have u23:=t fun p=>o198 g u15 u7 p
 have u24:=t fun p=>o560 g u4 p u16 u13
 have u25:=f fun p=>o151 g p u2 u17
 have u26:=t fun p=>o1089 g u11 u9 u18 p
 have u27:=t fun p=>o1047 g u3 u9 p u19
 have u28:=f fun p=>o428 g u15 u20 p
 have u29:=f fun p=>o429 g u15 u20 p
 have u30:=f fun p=>o232 g u21 p u19
 have u31:=f fun p=>o335 g u24 p u23
 have u32:=f fun p=>o426 g u15 p u26
 have u33:=f fun p=>o1090 g u11 p u19 u28
 have u34:=f fun p=>o1041 g u3 p a1 u32
 have u35:=t fun p=>o570 g u4 p a0 u33
 have u36:=t fun p=>o246 g u34 p u9
 have u37:=t fun p=>o72 g p u10 u35
 have u38:=t fun p=>o826 g u35 p u25 u6
 have u39:=t fun p=>o237 g u21 u36 p
 have u40:=f fun p=>o340 g u37 p u27
 have u41:=f fun p=>o349 g u38 p u23
 have u42:=f fun p=>o414 g u14 p u39
 have u43:=f fun p=>o422 g u8 p u39
 have u44:=t fun p=>r53 g p u27 u42 u43 u29 u34 a0 u28 u30 a3 a2
 have u45:=f fun p=>r54 g p u34 u44 u43 u29 a0 u28
 have u46:=t fun p=>o606 g p u40 u22 u45
 have u47:=t fun p=>o666 g p u0 u5 u45
 have u48:=t fun p=>o682 g p u0 u5 u45
 have u49:=f fun p=>o918 g p u31 a3 u45
 have u50:=f fun p=>o995 g p u41 a3 u45
 have u51:=f fun p=>o277 g p u46 u47
 have u52:=f fun p=>o314 g p u44 u48
 have u53:=t fun p=>o478 g u51 u52 p u50
 have u54:=t fun p=>o480 g u51 u52 u49 p
 have u55:=t fun p=>o481 g u51 u52 u49 p
 have u56:=f fun p=>o387 g u53 p u9
 have u57:=t fun p=>o1017 g u54 u41 a3 p
 have u58:=t fun p=>o1028 g u55 u56 u33 p
 o1103 g u57 u58 u19 u29
private lemma r56 (g:Ctx):F g 4 9 11→F g 3 4 12→F g 6 7 10→F g 5 8 11→F g 2 5 8→F g 3 6 11→F g 0 2 3→F g 11 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>r55 g p a2 a4 a3
 have u7:=t fun p=>r50 g a0 a1 a6 a7 p
 have u8:=t fun p=>o1038 g u2 u0 u1 p
 have u9:=f fun p=>o218 g u0 u3 p
 have u10:=t fun p=>o199 g u5 u4 p
 have u11:=f fun p=>o419 g u5 u4 p
 have u12:=t fun p=>o119 g p a0 u6
 have u13:=t fun p=>o1046 g u2 u7 a2 p
 have u14:=f fun p=>o217 g u9 u3 p
 have u15:=t fun p=>o1047 g u2 u7 p u11
 have u16:=t fun p=>o113 g p a5 u12
 have u17:=f fun p=>o836 g p u12 a4 a3
 have u18:=f fun p=>o428 g u10 u13 p
 have u19:=f fun p=>o429 g u10 u13 p
 have u20:=f fun p=>o383 g u16 p u15
 have u21:=t fun p=>o505 g a6 u17 a1 p
 have u22:=t fun p=>o506 g a6 u17 a1 p
 have u23:=f fun p=>o1090 g u8 p u11 u18
 have u24:=t fun p=>o1018 g u21 u20 u14 p
 have u25:=t fun p=>o1028 g u22 a0 u23 p
 o1103 g u24 u25 u11 u19
private lemma r57 (g:Ctx):F g 8 11 12→F g 6 7 10→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>o594 g p a3 a2 a0
 have u12:=f fun p=>o868 g p a3 a2 a0
 have u13:=t fun p=>r55 g p a1 a3 a2
 have u14:=f fun p=>o218 g u0 u5 p
 have u15:=t fun p=>o544 g p u0 u5 a0
 have u16:=t fun p=>o666 g p u0 u5 a0
 have u17:=t fun p=>o682 g p u0 u5 a0
 have u18:=f fun p=>o1043 g p u0 u5 a0
 have u19:=f fun p=>o190 g u1 p u6
 have u20:=t fun p=>o199 g u9 u7 p
 have u21:=f fun p=>o302 g p u9 u7
 have u22:=f fun p=>o390 g p u9 u7
 have u23:=f fun p=>o399 g p u9 u7
 have u24:=f fun p=>o419 g u9 u7 p
 have u25:=f fun p=>o421 g u9 u7 p
 have u26:=t fun p=>o23 g u4 p u11
 have u27:=f fun p=>o30 g u4 u12 p
 have u28:=f fun p=>o841 g p u13 a3 a2
 have u29:=f fun p=>o217 g u14 u5 p
 have u30:=f fun p=>o195 g u6 u18 p
 have u31:=t fun p=>o638 g u8 u6 u18 p
 have u32:=t fun p=>o198 g u20 u7 p
 have u33:=f fun p=>o16 g p u15 u21
 have u34:=f fun p=>o122 g p u16 u22
 have u35:=f fun p=>o127 g u22 u19 p
 have u36:=f fun p=>o150 g p u17 u23
 have u37:=f fun p=>o157 g u23 u19 p
 have u38:=f fun p=>o29 g u27 u12 p
 have u39:=t fun p=>o641 g u8 u30 p u2
 have u40:=f fun p=>o315 g u26 p u32
 have u41:=f fun p=>o917 g p u34 u6 u18
 have u42:=f fun p=>o922 g p u34 u6 u18
 have u43:=f fun p=>o124 g u35 u6 p
 have u44:=t fun p=>o628 g p u36 u6 u18
 have u45:=t fun p=>o647 g p u36 u6 u18
 have u46:=f fun p=>o994 g p u36 u6 u18
 have u47:=f fun p=>o152 g u37 u6 p
 have u48:=t fun p=>o1056 g u39 u0 u5 p
 have u49:=t fun p=>o461 g p u4 u28 u42
 have u50:=t fun p=>o562 g u4 p u43 u18
 have u51:=f fun p=>o455 g u48 p u10
 have u52:=f fun p=>o268 g u49 p u44
 have u53:=f fun p=>o271 g u49 u11 p
 have u54:=f fun p=>o283 g p u50 u16
 have u55:=f fun p=>o838 g u50 p a3 a2
 have u56:=t fun p=>o582 g u52 p u47 u18
 have u57:=t fun p=>r56 g p u41 a1 a2 a3 u55 u54 u51
 have u58:=f fun p=>o845 g u56 p a3 a2
 have u59:=f fun p=>o888 g p u57 u40 a2
 have u60:=t fun p=>o502 g u54 p u59 u46
 have u61:=f fun p=>o328 g u60 p u17
 have u62:=t fun p=>o601 g p u61 u47 u18
 have u63:=t fun p=>o651 g u61 p u29 a0
 have u64:=t fun p=>o656 g u61 u58 p u51
 have u65:=f fun p=>o274 g p u62 u45
 have u66:=f fun p=>o353 g u56 u63 p
 have u67:=f fun p=>o1047 g u3 p u66 u24
 have u68:=f fun p=>o1078 g u64 p u66 u25
 have u69:=f fun p=>o1081 g p u10 u66 u25
 have u70:=f fun p=>o1109 g u31 p u67 u68
 have u71:=t fun p=>o488 g u65 u38 p u70
 have u72:=t fun p=>o543 g u33 u30 p u70
 have u73:=t fun p=>o964 g u71 u61 p u69
 have u74:=t fun p=>o1074 g u72 u66 u24 p
 have u75:=t fun p=>o873 g u56 u73 u53 p
 o445 g u75 u74 u10
private lemma r58 (g:Ctx):F g 6 9 12→T g 2 4 6→F g 5 10 13→F g 3 4 6→F g 6 13 14→F g 2 3 9→F g 12 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1117 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1120 g p
 have u3:=f fun p=>o1122 g p
 have u4:=f fun p=>o354 g a1 p u0
 have u5:=t fun p=>o592 g p u3 u2 a0
 have u6:=f fun p=>o867 g p u3 u2 a0
 have u7:=f fun p=>o919 g p a3 u4 a0
 have u8:=t fun p=>o576 g u1 u6 p a6
 have u9:=t fun p=>o461 g p u1 a5 u7
 have u10:=t fun p=>o964 g u8 a3 p a4
 have u11:=f fun p=>o271 g u9 u5 p
 o873 g a1 u10 u11 a2
private lemma r59 (g:Ctx):T g 2 4 6→F g 12 14 15→F g 5 8 11→F g 3 4 6→F g 5 10 13→F g 6 8 10→F g 2 4 9→F g 2 5 8→F g 6 7 10→F g 7 10 13→T g 4 6 7→T g 2 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9 a10 _a11=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>o56 g p a3 a0
 have u10:=f fun p=>o845 g a0 p a7 a2
 have u11:=t fun p=>r55 g p a8 a7 a2
 have u12:=t fun p=>r57 g p a8 a2 a7
 have u13:=t fun p=>o84 g a0 a10 p
 have u14:=f fun p=>o286 g p a0 a10
 have u15:=f fun p=>o302 g p u7 u6
 have u16:=f fun p=>o418 g u7 u6 p
 have u17:=f fun p=>o420 g u7 u6 p
 have u18:=f fun p=>o421 g u7 u6 p
 have u19:=t fun p=>o57 g p a3 u9
 have u20:=f fun p=>o841 g p u11 a7 a2
 have u21:=f fun p=>r44 g p u12
 have u22:=f fun p=>o357 g u13 p u6
 have u23:=f fun p=>o17 g p u0 u15
 have u24:=f fun p=>o220 g a5 u16 p
 have u25:=f fun p=>o1042 g u2 p a5 u16
 have u26:=f fun p=>o1058 g u2 p a5 u17
 have u27:=f fun p=>o1081 g p u8 a5 u18
 have u28:=f fun p=>o3 g p u19 u14
 have u29:=t fun p=>o897 g u11 p u22 u4
 have u30:=f fun p=>o250 g u26 u21 p
 have u31:=t fun p=>r58 g p a0 a4 a3 u27 u20 a1
 have u32:=t fun p=>o511 g u28 u20 p u30
 have u33:=f fun p=>o1049 g u31 p a8 a9
 have u34:=f fun p=>o1075 g u31 p a5 u18
 have u35:=t fun p=>o147 g p u33 u32
 have u36:=f fun p=>o256 g u34 a1 p
 have u37:=t fun p=>o920 g u35 a3 u10 p
 have u38:=t fun p=>o512 g u28 u20 p u36
 have u39:=t fun p=>o541 g u23 u5 p u36
 have u40:=f fun p=>o1051 g u37 p a8 a9
 have u41:=t fun p=>o951 g u38 a3 p u27
 have u42:=t fun p=>o1072 g u39 u24 p u1
 have u43:=t fun p=>o545 g p u25 u40 u1
 have u44:=t fun p=>o623 g p u25 u40 u1
 have u45:=t fun p=>o963 g u38 p u40 u1
 have u46:=t fun p=>o873 g a0 u41 p a4
 have u47:=f fun p=>o422 g u7 p u42
 have u48:=t fun p=>o747 g u43 p a3 u10
 have u49:=t fun p=>o790 g u44 p a7 a2
 have u50:=f fun p=>o271 g p u49 u46
 have u51:=t fun p=>o719 g u48 u29 u50 p
 have u52:=t fun p=>o741 g u43 u50 u3 p
 have u53:=f fun p=>o312 g u51 p u6
 o859 g u52 u45 u53 u47
private lemma r60 (g:Ctx):F g 0 1 2→F g 7 8 12→T g 3 9 14→F g 6 8 10→F g 2 4 6→T g 2 9 12→F g 5 10 13→T g 7 11 13→F g 11 13 14→T g 4 11 13→T g 3 6 7→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>o216 g u0 a3 p
 have u9:=f fun p=>o1040 g u3 p u0 a1
 have u10:=f fun p=>o190 g u1 p u5
 have u11:=t fun p=>o199 g u7 u6 p
 have u12:=f fun p=>o390 g p u7 u6
 have u13:=f fun p=>o399 g p u7 u6
 have u14:=f fun p=>o419 g u7 u6 p
 have u15:=f fun p=>o122 g p a10 u12
 have u16:=f fun p=>o127 g u12 u10 p
 have u17:=f fun p=>o157 g u13 u10 p
 have u18:=t fun p=>o954 g a2 u15 u5 p
 have u19:=f fun p=>o124 g u16 u5 p
 have u20:=f fun p=>o152 g u17 u5 p
 have u21:=t fun p=>o1071 g u18 a3 u14 p
 have u22:=t fun p=>o459 g a0 u4 p u19
 have u23:=t fun p=>o468 g a0 p a4 u20
 have u24:=f fun p=>o428 g u11 p u21
 have u25:=t fun p=>o821 g u22 a10 p u13
 have u26:=f fun p=>o838 g u22 p a12 a11
 have u27:=f fun p=>o308 g u23 p a9
 have u28:=f fun p=>o304 g u23 u25 p
 have u29:=t fun p=>o959 g a2 u26 p a8
 have u30:=f fun p=>o1005 g p a7 u28 a6
 have u31:=f fun p=>o998 g p u29 u28 a6
 have u32:=f fun p=>o92 g u27 u30 p
 have u33:=t fun p=>o870 g a5 a4 u31 p
 have u34:=f fun p=>o1051 g u33 p u8 u24
 have u35:=t fun p=>o545 g p u9 u34 u2
 have u36:=t fun p=>o963 g a2 p u34 u2
 have u37:=t fun p=>o741 g u35 a0 u4 p
 have u38:=t fun p=>o742 g u35 a0 p u32
 have u39:=t fun p=>o859 g u37 u36 p a1
 o312 g u38 u39 u6
private lemma r61 (g:Ctx):T g 1 2 4→T g 0 1 2→F g 12 14 15→F g 9 12 13→F g 9 11 13→F g 11 13 14→T g 8 12 13→F g 0 2 3→F g 4 10 13→T g 7 11 13→T g 2 9 11→F g 5 8 11→T g 3 6 7→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=f fun p=>o268 g a1 a0 p
 have u7:=f fun p=>o269 g a1 a0 p
 have u8:=f fun p=>o190 g u0 p u3
 have u9:=t fun p=>o199 g u5 u4 p
 have u10:=f fun p=>o390 g p u5 u4
 have u11:=f fun p=>o399 g p u5 u4
 have u12:=t fun p=>o853 g a10 u6 p a11
 have u13:=f fun p=>o879 g p a9 u7 a8
 have u14:=t fun p=>o198 g u9 u4 p
 have u15:=t fun p=>o508 g a7 p u10 u8
 have u16:=f fun p=>o151 g p u0 u11
 have u17:=f fun p=>o821 g p a12 u6 u11
 have u18:=t fun p=>o852 g a10 u6 u11 p
 have u19:=f fun p=>o402 g u12 p a6
 have u20:=f fun p=>o297 g p u12 u14
 have u21:=f fun p=>o335 g u15 p u14
 have u22:=t fun p=>o630 g u6 u16 u3 p
 have u23:=f fun p=>o712 g a1 p u20 u11
 have u24:=f fun p=>o732 g p u20 u16 u3
 have u25:=t fun p=>o495 g u24 p a4 a5
 have u26:=t fun p=>o497 g u24 p a3 u1
 have u27:=t fun p=>o781 g u25 u2 u17 p
 have u28:=t fun p=>o813 g u26 u23 u13 p
 have u29:=f fun p=>o910 g u27 p u21 u19
 have u30:=f fun p=>o431 g u18 u28 p
 o1073 g u22 u29 u30 u1
private lemma r62 (g:Ctx):F g 6 11 12→T g 0 1 2→F g 5 10 13→F g 1 2 4→F g 2 5 8→F g 5 8 11→F g 9 12 13→F g 9 11 13→F g 11 13 14→F g 0 2 3→T g 3 9 14→F g 4 5 10→T g 6 9 14→F g 3 4 6→T g 3 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1120 g p
 have u3:=t fun p=>o1121 g p
 have u4:=f fun p=>o1122 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>o580 g a3 p a11 a2
 have u7:=t fun p=>o920 g a14 a13 p a0
 have u8:=t fun p=>o1073 g a12 a0 p u1
 have u9:=f fun p=>o190 g u0 p u2
 have u10:=f fun p=>o390 g p u5 u3
 have u11:=f fun p=>o825 g u6 p u4 u2
 have u12:=f fun p=>o998 g u7 p a11 a2
 have u13:=f fun p=>o1009 g p u8 a11 a2
 have u14:=f fun p=>o127 g u10 u9 p
 have u15:=f fun p=>o152 g u11 u2 p
 have u16:=t fun p=>o959 g a10 p u12 a8
 have u17:=f fun p=>o124 g u14 u2 p
 have u18:=t fun p=>o500 g a9 p a13 u15
 have u19:=f fun p=>o838 g p u16 a4 a5
 have u20:=f fun p=>o836 g u18 p a4 a5
 have u21:=f fun p=>o730 g p a9 u19 u17
 have u22:=t fun p=>o953 g a10 u20 p a8
 have u23:=t fun p=>o495 g u21 p a7 a8
 have u24:=t fun p=>o497 g u21 p a6 u1
 have u25:=t fun p=>o790 g u23 p a4 a5
 have u26:=t fun p=>o811 g u24 a3 p u13
 have u27:=f fun p=>o271 g a1 u25 p
 o874 g u26 u22 u27 a2
private lemma r63 (g:Ctx):T g 6 9 12→F g 2 4 6→F g 6 8 10→F g 5 10 13→F g 2 5 8→F g 5 8 11→F g 9 11 13→F g 0 2 3→F g 3 4 6→F g 12 14 15→F g 4 10 13→F g 6 7 10→F g 7 10 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r43 g a1 a6 a11 p a5 a4
 have u9:=t fun p=>r57 g p a11 a5 a4
 have u10:=t fun p=>o634 g a1 p a11 a12
 have u11:=f fun p=>o1049 g a0 p a11 a12
 have u12:=f fun p=>o265 g u2 a9 p
 have u13:=f fun p=>o218 g u0 u4 p
 have u14:=f fun p=>o190 g u1 p u5
 have u15:=t fun p=>o199 g u7 u6 p
 have u16:=f fun p=>o302 g p u7 u6
 have u17:=f fun p=>o399 g p u7 u6
 have u18:=f fun p=>o418 g u7 u6 p
 have u19:=f fun p=>o841 g p u8 a4 a5
 have u20:=t fun p=>o898 g u8 p u0 u4
 have u21:=f fun p=>r44 g p u9
 have u22:=f fun p=>o255 g u11 u12 p
 have u23:=t fun p=>o198 g u15 u6 p
 have u24:=f fun p=>o17 g p u1 u16
 have u25:=f fun p=>o150 g p u10 u17
 have u26:=f fun p=>o157 g u17 u14 p
 have u27:=f fun p=>o220 g a2 u18 p
 have u28:=t fun p=>o703 g a2 u18 p u2
 have u29:=f fun p=>o1042 g u3 p a2 u18
 have u30:=f fun p=>o6 g a7 u19 p
 have u31:=t fun p=>o509 g a7 u19 p u11
 have u32:=f fun p=>o256 g u22 a9 p
 have u33:=f fun p=>o152 g u26 u5 p
 have u34:=f fun p=>o213 g p u28 a3
 have u35:=t fun p=>o524 g u30 p a6 u21
 have u36:=t fun p=>o525 g u30 p u11 u2
 have u37:=t fun p=>o512 g a7 u19 p u32
 have u38:=t fun p=>o541 g u24 u5 p u32
 have u39:=t fun p=>o500 g a7 p a8 u33
 have u40:=t fun p=>o1069 g u38 u13 p u21
 have u41:=t fun p=>o1072 g u38 u27 p u2
 have u42:=f fun p=>o836 g u39 p a4 a5
 have u43:=f fun p=>o422 g u7 p u41
 have u44:=t fun p=>o953 g u37 u42 p u21
 have u45:=t fun p=>r60 g p u43 u37 a2 a1 u36 a3 u40 u21 u44 u20 a5 a4
 have u46:=f fun p=>r61 g p u45 a9 u11 a6 u21 u41 a7 a10 u40 u35 a5 u20
 have u47:=t fun p=>o577 g u46 p u25 u5
 have u48:=f fun p=>o349 g u47 p u23
 have u49:=t fun p=>o893 g u8 p u48 a5
 have u50:=f fun p=>o327 g u39 u49 p
 have u51:=t fun p=>r62 g p u45 a3 u46 a4 a5 u11 a6 u21 a7 u37 u50 u38 a8 u31
 have u52:=f fun p=>o986 g p u51 u50 u34
 have u53:=f fun p=>o1051 g u51 p a11 a12
 have u54:=f fun p=>o785 g p u46 a1 u52
 o623 g u54 u29 u53 u2
private lemma r64 (g:Ctx):F g 12 14 15→F g 0 2 3→F g 5 10 13→F g 2 5 8→F g 5 8 11→F g 9 11 13→F g 6 8 10→F g 3 4 6→F g 4 10 13→F g 6 7 10→F g 7 10 13→F g 2 4 9→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r51 g a5 p a4 a3 a9
 have u8:=t fun p=>r57 g p a9 a4 a3
 have u9:=f fun p=>o190 g u1 p u4
 have u10:=f fun p=>o399 g p u6 u5
 have u11:=f fun p=>o841 g p u7 a3 a4
 have u12:=f fun p=>r44 g p u8
 have u13:=f fun p=>o150 g p a12 u10
 have u14:=f fun p=>o157 g u10 u9 p
 have u15:=f fun p=>o6 g a1 u11 p
 have u16:=f fun p=>o152 g u14 u4 p
 have u17:=t fun p=>o524 g u15 p a5 u12
 have u18:=t fun p=>o855 g u17 p u0 u3
 have u19:=f fun p=>r59 g p a0 a4 a7 a2 a6 a11 a3 a9 a10 a12 u18
 have u20:=f fun p=>r63 g p u19 a6 a2 a3 a4 a5 a1 a7 a0 a8 a9 a10
 have u21:=t fun p=>o582 g p u19 u16 u20
 have u22:=t fun p=>o628 g p u13 u4 u20
 have u23:=f fun p=>o919 g p a7 u16 u20
 have u24:=f fun p=>o268 g p u21 u22
 o461 g u24 u2 u11 u23
private lemma r65 (g:Ctx):F g 2 4 5→F g 0 2 3→F g 11 13 14→F g 9 11 13→F g 11 12 14→F g 6 8 12→T g 2 9 11→F g 5 8 11→T g 3 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>o853 g a6 a0 p a7
 have u9:=f fun p=>o218 g u0 u4 p
 have u10:=f fun p=>o190 g u1 p u5
 have u11:=t fun p=>o199 g u7 u6 p
 have u12:=f fun p=>o390 g p u7 u6
 have u13:=f fun p=>o399 g p u7 u6
 have u14:=t fun p=>o198 g u11 u6 p
 have u15:=t fun p=>o508 g a1 p u12 u10
 have u16:=f fun p=>o151 g p u1 u13
 have u17:=f fun p=>o821 g p a8 a0 u13
 have u18:=t fun p=>o852 g a6 a0 u13 p
 have u19:=f fun p=>o297 g p u8 u14
 have u20:=f fun p=>o335 g u15 p u14
 have u21:=t fun p=>o630 g a0 u16 u5 p
 have u22:=f fun p=>o732 g p u19 u16 u5
 have u23:=t fun p=>o1068 g u21 u9 p a4
 have u24:=t fun p=>o1072 g u21 a5 p u2
 have u25:=t fun p=>o495 g u22 p a3 a2
 have u26:=f fun p=>o431 g u18 u23 p
 have u27:=f fun p=>o402 g u8 p u24
 have u28:=t fun p=>o781 g u25 u3 u17 p
 have u29:=t fun p=>o1073 g u21 p u26 u2
 o910 g u28 u29 u20 u27
private lemma r66 (g:Ctx):T g 6 11 12→T g 0 1 2→F g 2 3 9→T g 3 9 13→F g 3 4 6→F g 5 10 13→F g 6 8 10→F g 2 5 8→F g 5 8 11→F g 1 2 4→F g 4 5 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>o1117 g p
 have u2:=f fun p=>o1118 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=t fun p=>r38 g p
 have u6:=t fun p=>o936 g a3 p a10 a5
 have u7:=f fun p=>o28 g u2 a2 p
 have u8:=f fun p=>o418 g u4 u3 p
 have u9:=f fun p=>o419 g u4 u3 p
 have u10:=f fun p=>o421 g u4 u3 p
 have u11:=f fun p=>o27 g u7 a2 p
 have u12:=t fun p=>o703 g a6 u8 p u0
 have u13:=f fun p=>o1042 g u1 p a6 u8
 have u14:=f fun p=>o1052 g a0 p a6 u9
 have u15:=f fun p=>o1081 g p u5 a6 u10
 have u16:=f fun p=>o213 g p u12 a5
 have u17:=t fun p=>o623 g p u13 u14 u0
 have u18:=f fun p=>o986 g p a0 a10 u16
 have u19:=t fun p=>o790 g u17 p a7 a8
 have u20:=t fun p=>o785 g u17 a9 p u18
 have u21:=t fun p=>o794 g u17 p a4 u18
 have u22:=f fun p=>o271 g a1 u19 p
 have u23:=f fun p=>o274 g p u21 u6
 have u24:=f fun p=>o861 g u20 p u22 u16
 have u25:=f fun p=>o873 g u20 p u22 a5
 have u26:=t fun p=>o657 g a4 u24 p u0
 have u27:=f fun p=>o951 g p a4 u25 u15
 have u28:=f fun p=>o1079 g u26 p a6 u10
 have u29:=t fun p=>o486 g u23 u11 u27 p
 o1112 g u29 u13 u14 u28
private lemma r67 (g:Ctx):T g 0 1 2→F g 9 12 13→F g 5 10 13→F g 2 5 8→F g 5 8 11→F g 2 3 9→F g 9 11 13→F g 11 13 14→F g 0 2 3→F g 4 5 10→F g 3 4 6→T g 3 9 12→F g 6 8 10→F g 11 12 14→T g 2 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=f fun p=>o1120 g p
 have u1:=t fun p=>o1121 g p
 have u2:=f fun p=>o1122 g p
 have u3:=t fun p=>o1123 g p
 have u4:=f fun p=>o251 g a6 a7 p
 have u5:=f fun p=>o268 g a0 p a14
 have u6:=f fun p=>o825 g a14 p u2 u0
 have u7:=f fun p=>o421 g u3 u1 p
 have u8:=f fun p=>o250 g u4 a7 p
 have u9:=f fun p=>o152 g u6 u0 p
 have u10:=t fun p=>o511 g a8 a5 p u8
 have u11:=f fun p=>r66 g p a0 a5 u10 a10 a2 a12 a3 a4 u5 a9
 have u12:=t fun p=>o654 g a10 p u11 a13
 have u13:=f fun p=>o845 g p u12 a3 a4
 have u14:=t fun p=>o583 g u5 u13 u9 p
 have u15:=f fun p=>o1076 g u14 p a12 u7
 have u16:=f fun p=>r62 g u11 a0 a2 u5 a3 a4 a1 a6 a7 a8 p a9 u14 a10 a11
 o512 g a8 a5 u16 u15
private lemma r68 (g:Ctx):F g 0 2 3→F g 5 10 13→F g 2 5 8→F g 3 4 6→F g 5 8 11→F g 9 11 13→F g 6 8 10→F g 6 7 10→F g 7 10 13→F g 4 10 13→F g 2 4 9→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r51 g a5 p a4 a2 a7
 have u11:=t fun p=>r57 g p a7 a4 a2
 have u12:=t fun p=>r64 g p a0 a1 a2 a4 a5 a6 a3 a9 a7 a8 a10 a11
 have u13:=t fun p=>o692 g u0 u1 p a5
 have u14:=f fun p=>o190 g u2 p u7
 have u15:=t fun p=>o199 g u9 u8 p
 have u16:=f fun p=>o302 g p u9 u8
 have u17:=f fun p=>o390 g p u9 u8
 have u18:=f fun p=>o399 g p u9 u8
 have u19:=f fun p=>o418 g u9 u8 p
 have u20:=f fun p=>o421 g u9 u8 p
 have u21:=f fun p=>o841 g p u10 a2 a4
 have u22:=t fun p=>o898 g u10 p u0 u6
 have u23:=f fun p=>r44 g p u11
 have u24:=f fun p=>o454 g u11 p u12
 have u25:=t fun p=>o233 g u13 u11 p
 have u26:=t fun p=>o198 g u15 u8 p
 have u27:=f fun p=>o17 g p u2 u16
 have u28:=f fun p=>o127 g u17 u14 p
 have u29:=f fun p=>o157 g u18 u14 p
 have u30:=f fun p=>o220 g a6 u19 p
 have u31:=f fun p=>o1042 g u4 p a6 u19
 have u32:=f fun p=>o1080 g p u12 a6 u20
 have u33:=f fun p=>o6 g a0 u21 p
 have u34:=f fun p=>o451 g u25 p u12
 have u35:=f fun p=>o124 g u28 u7 p
 have u36:=f fun p=>o126 g u28 u14 p
 have u37:=f fun p=>o152 g u29 u7 p
 have u38:=t fun p=>o522 g u33 p u31 u24
 have u39:=t fun p=>o510 g a0 u21 p u34
 have u40:=t fun p=>o538 g u27 u7 p u34
 have u41:=t fun p=>o500 g a0 p a3 u37
 have u42:=t fun p=>r65 g p a0 u23 a5 u24 u30 u38 a4 u22
 have u43:=f fun p=>o1049 g u40 p a7 a8
 have u44:=f fun p=>o349 g u42 p u26
 have u45:=t fun p=>o893 g u10 p u44 a4
 have u46:=f fun p=>o327 g u41 u45 p
 have u47:=f fun p=>r67 g p u43 a1 a2 a4 u21 a5 u23 a0 u46 a3 u39 a6 u24 u42
 have u48:=t fun p=>o459 g u47 u5 p u35
 have u49:=t fun p=>o460 g u47 u5 p u36
 have u50:=t fun p=>o463 g u47 u5 u21 p
 have u51:=f fun p=>o345 g u49 p u8
 have u52:=t fun p=>o949 g u50 a3 u37 p
 have u53:=t fun p=>o950 g u50 a3 p u32
 have u54:=t fun p=>o1072 g u52 u30 p u3
 have u55:=f fun p=>o1000 g u53 p u46 a1
 have u56:=f fun p=>o422 g u9 p u54
 have u57:=t fun p=>o960 g u50 p u55 u3
 have u58:=t fun p=>o961 g u50 u51 u56 p
 have u59:=t fun p=>o856 g u48 u57 a2 p
 o442 g u59 u58 u12
private lemma r69 (g:Ctx):T g 10 13 14→F g 6 8 10→F g 5 8 11→F g 2 5 8→F g 3 4 6→F g 9 11 13→F g 6 7 10→F g 2 4 9→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r38 g p
 have u8:=t fun p=>r51 g a5 p a2 a3 a6
 have u9:=t fun p=>r57 g p a6 a2 a3
 have u10:=f fun p=>o218 g u0 u3 p
 have u11:=f fun p=>o190 g u1 p u4
 have u12:=t fun p=>o199 g u6 u5 p
 have u13:=f fun p=>o390 g p u6 u5
 have u14:=f fun p=>o399 g p u6 u5
 have u15:=f fun p=>o412 g p a0 u7
 have u16:=f fun p=>o445 g p a0 u7
 have u17:=f fun p=>o450 g p a0 u7
 have u18:=t fun p=>o898 g u8 p u0 u3
 have u19:=f fun p=>r44 g p u9
 have u20:=t fun p=>o198 g u12 u5 p
 have u21:=f fun p=>o127 g u13 u11 p
 have u22:=f fun p=>o150 g p a8 u14
 have u23:=f fun p=>o157 g u14 u11 p
 have u24:=t fun p=>r68 g p u16 a3 a4 a2 a5 a1 a6 u17 u15 a7 a8
 have u25:=f fun p=>o124 g u21 u4 p
 have u26:=f fun p=>o152 g u23 u4 p
 have u27:=f fun p=>o283 g u24 p u18
 have u28:=t fun p=>o550 g u2 p a4 u26
 have u29:=t fun p=>o564 g u2 u27 u25 p
 have u30:=f fun p=>o280 g u24 u28 p
 have u31:=f fun p=>o281 g u24 u28 p
 have u32:=t fun p=>o1069 g u29 u10 p u19
 have u33:=t fun p=>o893 g u8 u30 p a2
 have u34:=f fun p=>o930 g p u32 u31 u15
 have u35:=f fun p=>o297 g p u33 u20
 have u36:=f fun p=>o718 g u24 p u35 u14
 have u37:=f fun p=>o732 g p u35 u22 u4
 have u38:=f fun p=>o782 g p u2 u36 u34
 o495 g u37 u38 a5 u19
private lemma r70 (g:Ctx):F g 6 8 10→F g 3 4 6→F g 2 5 8→F g 5 8 11→F g 9 11 13→F g 6 7 10→F g 2 4 9→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r51 g a4 p a3 a2 a5
 have u9:=t fun p=>r57 g p a5 a3 a2
 have u10:=f fun p=>r69 g p a0 a3 a2 a1 a4 a5 a6 a7
 have u11:=f fun p=>o190 g u0 p u4
 have u12:=f fun p=>o302 g p u7 u5
 have u13:=f fun p=>o390 g p u7 u5
 have u14:=f fun p=>o399 g p u7 u5
 have u15:=f fun p=>o418 g u7 u5 p
 have u16:=f fun p=>o419 g u7 u5 p
 have u17:=f fun p=>o421 g u7 u5 p
 have u18:=f fun p=>o841 g p u8 a2 a3
 have u19:=f fun p=>o17 g p u0 u12
 have u20:=f fun p=>o123 g p u0 u13
 have u21:=f fun p=>o150 g p a7 u14
 have u22:=f fun p=>o157 g u14 u11 p
 have u23:=t fun p=>o703 g a0 u15 p u1
 have u24:=f fun p=>o1042 g u2 p a0 u15
 have u25:=f fun p=>o1071 g p a0 u16 u10
 have u26:=f fun p=>o1093 g u9 p u16 u10
 have u27:=f fun p=>o152 g u22 u4 p
 have u28:=t fun p=>o541 g u19 u4 u25 p
 have u29:=t fun p=>o593 g p u6 u4 u25
 have u30:=t fun p=>o630 g p u21 u4 u25
 have u31:=f fun p=>o954 g p u20 u4 u25
 have u32:=t fun p=>o463 g p u3 u18 u31
 have u33:=f fun p=>o268 g u32 p u30
 have u34:=f fun p=>o271 g u32 u29 p
 have u35:=t fun p=>o583 g u33 p u27 u25
 have u36:=f fun p=>o845 g u35 p a2 a3
 have u37:=t fun p=>o654 g a1 u36 p u26
 have u38:=f fun p=>o1052 g u37 p a0 u16
 have u39:=t fun p=>o1112 g u28 u24 u38 p
 have u40:=f fun p=>o444 g p u23 u39
 have u41:=f fun p=>o1079 g p u39 a0 u17
 have u42:=f fun p=>o861 g u35 p u34 u40
 o657 g a1 u42 u41 u1
private lemma r71 (g:Ctx):F g 1 9 11→T g 3 9 14→F g 10 13 15→T g 8 11 13→F g 0 2 3→F g 9 11 12→F g 11 12 14→False:=
 fun a0 a1 a2 a3 _a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>o624 g a0 a5 a6 p
 have u7:=t fun p=>o623 g a0 a5 p u2
 have u8:=f fun p=>o390 g p u5 u4
 have u9:=f fun p=>o419 g u5 u4 p
 have u10:=t fun p=>o240 g a3 u7 p
 have u11:=f fun p=>o123 g p u1 u8
 have u12:=f fun p=>o1105 g p u6 u9 a2
 have u13:=f fun p=>o422 g u5 p u10
 have u14:=t fun p=>o954 g a1 u11 u3 p
 o1065 g u14 u0 u13 u12
private lemma r72 (g:Ctx):T g 11 12 13→F g 10 13 15→T g 6 9 14→T g 6 9 15→F g 11 12 14→T g 5 6 11→T g 8 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1121 g p
 have u2:=t fun p=>o1123 g p
 have u3:=f fun p=>o415 g a5 p a0
 have u4:=t fun p=>o240 g a6 a0 p
 have u5:=f fun p=>o419 g u2 u1 p
 have u6:=t fun p=>o1086 g a3 u3 a4 p
 have u7:=f fun p=>o422 g u2 p u4
 have u8:=f fun p=>o1105 g p u6 u5 a1
 o1065 g a2 u0 u7 u8
private lemma r73 (g:Ctx):F g 10 13 14→F g 1 2 4→T g 2 3 4→T g 3 6 7→F g 4 5 11→T g 3 4 5→F g 2 4 6→F g 3 4 8→F g 4 8 11→F g 4 10 11→F g 2 3 9→F g 6 7 10→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>o280 g p a2 a5
 have u8:=f fun p=>o326 g a2 a5 p
 have u9:=f fun p=>r44 g p a12
 have u10:=t fun p=>o199 g u6 u5 p
 have u11:=f fun p=>o418 g u6 u5 p
 have u12:=f fun p=>o419 g u6 u5 p
 have u13:=f fun p=>o152 g u8 u4 p
 have u14:=t fun p=>o658 g a7 a8 p u9
 have u15:=f fun p=>o1093 g a12 p u12 a0
 have u16:=t fun p=>o583 g a1 a6 u13 p
 have u17:=t fun p=>o584 g a1 a6 u13 p
 have u18:=t fun p=>o1063 g u16 u0 u1 p
 have u19:=t fun p=>o1067 g u16 a11 p a0
 have u20:=t fun p=>o1095 g u18 u11 p u2
 have u21:=f fun p=>o429 g u10 u19 p
 have u22:=f fun p=>o426 g u10 p u20
 have u23:=f fun p=>o1098 g u18 p u12 u21
 have u24:=f fun p=>o1041 g u3 p a11 u22
 have u25:=t fun p=>o512 g u7 a10 p u23
 have u26:=t fun p=>r71 g p u25 u21 u14 u7 u24 u15
 have u27:=t fun p=>o785 g u26 a1 a6 p
 have u28:=t fun p=>o788 g u26 a1 p a9
 have u29:=t fun p=>o795 g u26 p a7 a8
 have u30:=t fun p=>o154 g a4 p u27
 have u31:=f fun p=>o363 g u28 p u20
 have u32:=f fun p=>o274 g p u29 a5
 have u33:=f fun p=>r72 g p u21 u16 u17 u15 u30 u14
 have u34:=t fun p=>o545 g p u24 u33 u2
 have u35:=t fun p=>o1073 g u16 p u33 u2
 have u36:=t fun p=>o748 g u34 p a7 a8
 have u37:=t fun p=>o988 g u27 u35 p u22
 have u38:=t fun p=>o175 g u37 u19 p
 have u39:=f fun p=>o358 g p u37 u19
 have u40:=t fun p=>o174 g u38 u19 p
 have u41:=f fun p=>o764 g p a3 a1 u39
 have u42:=f fun p=>o293 g u36 p u40
 have u43:=t fun p=>o743 g u34 u32 u41 p
 o909 g u43 u35 u42 u31
private lemma r74 (g:Ctx):F g 11 12 13→F g 1 2 4→F g 2 4 6→F g 4 5 10→F g 5 10 12→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1116 g p
 have u1:=f fun p=>o1120 g p
 have u2:=f fun p=>o1122 g p
 have u3:=t fun p=>o579 g a1 p a3 a4
 have u4:=t fun p=>o623 g p a5 a0 u0
 have u5:=f fun p=>o825 g u3 p u2 u1
 have u6:=t fun p=>o785 g u4 a1 a2 p
 have u7:=f fun p=>o152 g u5 u1 p
 have u8:=f fun p=>o986 g u6 p a3 a4
 have u9:=t fun p=>o583 g a1 a2 u7 p
 o1073 g u9 u8 a0 u0
private lemma r75 (g:Ctx):T g 0 1 2→T g 2 4 5→F g 2 5 8→F g 5 8 11→F g 9 11 13→F g 3 4 6→F g 6 7 10→F g 3 4 8→F g 2 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=f fun p=>o268 g a0 p a1
 have u12:=f fun p=>o844 g a1 p a2 a3
 have u13:=t fun p=>r51 g a4 p a3 a2 a6
 have u14:=t fun p=>r57 g p a6 a3 a2
 have u15:=f fun p=>o228 g u7 p u5
 have u16:=f fun p=>o825 g a1 p u8 u6
 have u17:=t fun p=>o199 g u9 u7 p
 have u18:=f fun p=>o418 g u9 u7 p
 have u19:=f fun p=>o161 g u12 a3 p
 have u20:=f fun p=>o841 g p u13 a2 a3
 have u21:=t fun p=>o898 g u13 p u0 u5
 have u22:=f fun p=>r44 g p u14
 have u23:=f fun p=>o152 g u16 u6 p
 have u24:=t fun p=>o198 g u17 u7 p
 have u25:=f fun p=>o179 g u19 u15 p
 have u26:=t fun p=>o551 g u4 p a7 u19
 have u27:=f fun p=>o251 g a4 u22 p
 have u28:=t fun p=>o582 g u11 a8 u23 p
 have u29:=t fun p=>o583 g u11 a8 u23 p
 have u30:=f fun p=>o349 g a1 p u24
 have u31:=f fun p=>o250 g u27 u22 p
 have u32:=t fun p=>o1063 g u29 u0 u1 p
 have u33:=t fun p=>o893 g u13 p u30 a3
 have u34:=t fun p=>o573 g u4 u20 p u31
 have u35:=t fun p=>o1095 g u32 u18 p u2
 have u36:=f fun p=>o280 g p u26 u33
 have u37:=f fun p=>o327 g u26 u33 p
 have u38:=t fun p=>r73 g p u11 u26 u21 u12 u33 a8 a7 u19 u25 u20 a6 u14
 have u39:=f fun p=>o426 g u17 p u35
 have u40:=f fun p=>o428 g u17 p u38
 have u41:=f fun p=>o445 g p u38 u10
 have u42:=f fun p=>o1041 g u3 p a6 u39
 have u43:=f fun p=>o1049 g u28 p a6 u40
 have u44:=f fun p=>o213 g p u35 u41
 have u45:=t fun p=>o147 g p u43 u34
 have u46:=t fun p=>r74 g p u11 a8 u37 u44 u42
 have u47:=f fun p=>o453 g u14 u46 p
 have u48:=f fun p=>o1051 g p u46 a6 u40
 have u49:=f fun p=>o255 g u43 u47 p
 have u50:=t fun p=>o585 g u11 a8 p u48
 have u51:=f fun p=>r62 g u48 a0 u41 u11 a2 a3 u43 a4 u22 u36 p u37 u29 a5 u45
 have u52:=f fun p=>o998 g u50 p u37 u41
 have u53:=t fun p=>o512 g u36 u20 u51 p
 have u54:=f fun p=>o226 g u52 u22 p
 have u55:=t fun p=>o256 g u49 p u53
 have u56:=t fun p=>o1077 g u29 u53 p u47
 have u57:=f fun p=>o454 g u14 p u55
 have u58:=f fun p=>o1000 g p u56 u37 u41
 have u59:=f fun p=>o224 g u54 u57 p
 o586 g u11 a8 u58 u59
private lemma r76 (g:Ctx):F g 6 11 12→F g 4 5 10→T g 8 11 12→T g 3 9 14→F g 3 6 11→F g 3 4 6→T g 3 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1121 g p
 have u1:=t fun p=>o1123 g p
 have u2:=t fun p=>r38 g p
 have u3:=f fun p=>r44 g p a2
 have u4:=t fun p=>o958 g a3 a4 a0 p
 have u5:=t fun p=>o920 g a6 a5 p a0
 have u6:=f fun p=>o419 g u1 u0 p
 have u7:=t fun p=>o959 g a3 a4 p u3
 have u8:=t fun p=>o1093 g a2 u4 u6 p
 have u9:=t fun p=>o998 g u5 u7 a1 p
 o445 g u9 u8 u2
private lemma r77 (g:Ctx):T g 11 12 13→F g 0 1 2→T g 3 9 15→F g 9 11 12→T g 8 11 12→T g 6 9 14→F g 6 7 10→T g 6 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1118 g p
 have u2:=t fun p=>o1121 g p
 have u3:=t fun p=>o1123 g p
 have u4:=t fun p=>r38 g p
 have u5:=t fun p=>o241 g a4 a0 p
 have u6:=t fun p=>o1051 g a7 a0 a6 p
 have u7:=t fun p=>o199 g u3 u2 p
 have u8:=f fun p=>o419 g u3 u2 p
 have u9:=t fun p=>o240 g u5 a0 p
 have u10:=f fun p=>o450 g u6 p u4
 have u11:=f fun p=>o429 g u7 u6 p
 have u12:=f fun p=>o422 g u3 p u9
 have u13:=f fun p=>o1093 g a4 p u8 u10
 have u14:=t fun p=>o1065 g a5 u0 u12 p
 have u15:=f fun p=>o1105 g u14 p u8 u11
 have u16:=t fun p=>o546 g p a3 u13 u15
 have u17:=t fun p=>o971 g a2 p u13 u15
 have u18:=t fun p=>o741 g u16 a1 u1 p
 o348 g u18 u17 a0
private lemma r78 (g:Ctx):T g 2 4 5→F g 3 4 6→F g 2 5 8→F g 6 7 10→T g 6 8 10→F g 5 8 11→F g 9 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r38 g p
 have u12:=f fun p=>o844 g a0 p a2 a5
 have u13:=t fun p=>r55 g p a3 a2 a5
 have u14:=t fun p=>r57 g p a3 a5 a2
 have u15:=t fun p=>o692 g u0 u1 p a6
 have u16:=f fun p=>o218 g u0 u6 p
 have u17:=f fun p=>o190 g u2 p u7
 have u18:=f fun p=>o227 g u8 p u6
 have u19:=f fun p=>o825 g a0 p u9 u7
 have u20:=t fun p=>o199 g u10 u8 p
 have u21:=f fun p=>o390 g p u10 u8
 have u22:=f fun p=>o418 g u10 u8 p
 have u23:=f fun p=>o161 g u12 a5 p
 have u24:=f fun p=>o841 g p u13 a2 a5
 have u25:=t fun p=>o898 g u13 p u0 u6
 have u26:=f fun p=>o217 g u16 u6 p
 have u27:=f fun p=>o219 g u16 u18 p
 have u28:=f fun p=>o152 g u19 u7 p
 have u29:=t fun p=>o198 g u20 u8 p
 have u30:=f fun p=>o127 g u21 u17 p
 have u31:=f fun p=>o177 g p u15 u23
 have u32:=t fun p=>o895 g u13 a1 p u26
 have u33:=t fun p=>o896 g u13 a1 p u27
 have u34:=t fun p=>o550 g u5 p a1 u28
 have u35:=f fun p=>o349 g a0 p u29
 have u36:=f fun p=>o124 g u30 u7 p
 have u37:=f fun p=>o126 g u30 u17 p
 have u38:=f fun p=>o353 g p u32 a4
 have u39:=t fun p=>o166 g u33 a4 p
 have u40:=t fun p=>o893 g u13 p u35 a5
 have u41:=f fun p=>o332 g u34 p u39
 have u42:=f fun p=>o280 g p u34 u40
 have u43:=f fun p=>o327 g u34 u40 p
 have u44:=f fun p=>r75 g p a0 a2 a5 a6 a1 a3 u41 u38
 have u45:=f fun p=>o0 g u44 u42 p
 have u46:=t fun p=>o459 g u44 u5 p u36
 have u47:=t fun p=>o460 g u44 u5 p u37
 have u48:=t fun p=>o461 g u44 u5 u24 p
 have u49:=t fun p=>o463 g u44 u5 u24 p
 have u50:=t fun p=>o464 g u44 u5 u24 p
 have u51:=f fun p=>o338 g u46 u25 p
 have u52:=f fun p=>o340 g u46 p a4
 have u53:=f fun p=>o838 g u46 p a2 a5
 have u54:=f fun p=>o345 g u47 p u8
 have u55:=t fun p=>o949 g u49 a1 u28 p
 have u56:=t fun p=>o952 g u49 u41 u31 p
 have u57:=t fun p=>r76 g p u43 u14 u49 u53 a1 u48
 have u58:=t fun p=>o483 g u45 p u54 u1
 have u59:=t fun p=>o1070 g u55 u51 p u3
 have u60:=t fun p=>o1095 g u56 u22 p u3
 have u61:=f fun p=>o319 g u58 p u59
 have u62:=f fun p=>o426 g u20 p u60
 have u63:=f fun p=>o128 g u21 u61 p
 have u64:=f fun p=>o1041 g u4 p a3 u62
 have u65:=t fun p=>o956 g u49 u63 p u3
 have u66:=f fun p=>r77 g p u44 u50 u64 u14 u55 a3 u57
 have u67:=t fun p=>o545 g p u64 u66 u3
 have u68:=t fun p=>o963 g u49 p u66 u3
 have u69:=t fun p=>o741 g u67 u44 u5 p
 have u70:=t fun p=>o750 g u67 p u52 u26
 have u71:=t fun p=>o858 g u69 u68 a2 p
 have u72:=t fun p=>o860 g u69 u68 p u62
 have u73:=t fun p=>o720 g u70 u25 u44 p
 have u74:=t fun p=>o211 g u71 u65 p
 have u75:=f fun p=>o313 g u73 u72 p
 have u76:=f fun p=>o443 g u74 p u11
 have u77:=t fun p=>o1067 g u55 a3 u75 p
 have u78:=t fun p=>o957 g u49 u52 p u76
 have u79:=f fun p=>o445 g p u77 u11
 o997 g u32 u78 u43 u79
private lemma r79 (g:Ctx):F g 3 4 6→F g 9 11 13→F g 6 7 10→F g 5 8 11→F g 2 5 8→F g 2 4 9→T g 4 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=t fun p=>r51 g a1 p a3 a4 a2
 have u11:=t fun p=>r57 g p a2 a3 a4
 have u12:=t fun p=>r70 g p a0 a4 a3 a1 a2 a5 a6
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=f fun p=>o190 g u2 p u6
 have u15:=f fun p=>o227 g u7 p u5
 have u16:=f fun p=>o228 g u7 p u5
 have u17:=t fun p=>o189 g u2 u8 p
 have u18:=t fun p=>o199 g u8 u7 p
 have u19:=f fun p=>o390 g p u8 u7
 have u20:=f fun p=>o399 g p u8 u7
 have u21:=f fun p=>o418 g u8 u7 p
 have u22:=f fun p=>o419 g u8 u7 p
 have u23:=f fun p=>o841 g p u10 a4 a3
 have u24:=t fun p=>o898 g u10 p u0 u5
 have u25:=f fun p=>r44 g p u11
 have u26:=f fun p=>r78 g p a0 a4 a2 u12 a3 a1
 have u27:=f fun p=>o217 g u13 u5 p
 have u28:=f fun p=>o219 g u13 u15 p
 have u29:=f fun p=>o205 g a3 u16 p
 have u30:=f fun p=>o398 g p u17 u12
 have u31:=t fun p=>o198 g u18 u7 p
 have u32:=f fun p=>o127 g u19 u14 p
 have u33:=t fun p=>o560 g u4 p u19 u14
 have u34:=f fun p=>o28 g u4 u23 p
 have u35:=t fun p=>o578 g p u26 u20 u14
 have u36:=f fun p=>o821 g p u24 u26 u20
 have u37:=t fun p=>o628 g u26 u30 u6 p
 have u38:=t fun p=>o630 g u26 u30 u6 p
 have u39:=f fun p=>o124 g u32 u6 p
 have u40:=f fun p=>o53 g u33 p u26
 have u41:=f fun p=>o837 g u33 p a4 a3
 have u42:=t fun p=>o598 g u34 p a1 u25
 have u43:=f fun p=>o25 g u4 u36 p
 have u44:=t fun p=>o566 g u4 u36 p u28
 have u45:=t fun p=>o1063 g u38 u0 u1 p
 have u46:=t fun p=>o1069 g u38 u13 p u25
 have u47:=t fun p=>o459 g p u4 u36 u39
 have u48:=t fun p=>o893 g u10 u40 p a3
 have u49:=t fun p=>o894 g u10 u40 p u29
 have u50:=f fun p=>o129 g u41 a3 p
 have u51:=t fun p=>o132 g u44 u12 p
 have u52:=t fun p=>o1095 g u45 u21 p u3
 have u53:=f fun p=>o297 g p u48 u31
 have u54:=f fun p=>o404 g u49 p u52
 have u55:=f fun p=>o712 g u47 p u53 u20
 have u56:=f fun p=>o732 g p u53 u30 u6
 have u57:=t fun p=>o495 g u56 p a1 u25
 have u58:=t fun p=>o783 g u57 u4 p u50
 have u59:=t fun p=>o790 g u57 p a4 a3
 have u60:=t fun p=>o791 g u57 u43 p u27
 have u61:=t fun p=>o793 g u57 u55 p u15
 have u62:=f fun p=>o284 g p u58 u51
 have u63:=f fun p=>o271 g u47 u59 p
 have u64:=f fun p=>o864 g u60 p u63 u54
 have u65:=t fun p=>o1072 g u38 u64 p u3
 have u66:=t fun p=>r65 g u26 u62 u25 a1 p u64 u42 a3 u24
 have u67:=f fun p=>o454 g u11 u66 p
 have u68:=t fun p=>o1093 g u11 u66 u22 p
 have u69:=f fun p=>o376 g u61 p u68
 have u70:=f fun p=>o412 g p u68 u9
 have u71:=f fun p=>o1049 g u37 p a2 u69
 r61 g u35 u47 u67 u71 a1 u25 u65 u62 u70 u46 u42 a3 u24
private lemma r80 (g:Ctx):F g 0 1 9→F g 5 10 13→T g 6 11 13→T g 0 1 2→F g 1 2 6→F g 6 11 12→F g 2 5 8→F g 5 8 11→F g 9 12 13→F g 9 11 13→F g 11 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1116 g p
 have u1:=t fun p=>o495 g a0 p a9 a10
 have u2:=t fun p=>o497 g a0 p a8 u0
 have u3:=t fun p=>o790 g u1 p a6 a7
 have u4:=t fun p=>o812 g u2 a4 p a5
 have u5:=f fun p=>o271 g a3 u3 p
 o876 g u4 a2 u5 a1
private lemma r81 (g:Ctx):T g 10 13 14→T g 11 12 13→F g 3 4 9→F g 2 3 4→F g 2 5 8→F g 5 8 11→F g 9 11 13→F g 6 7 10→T g 6 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r38 g p
 have u8:=t fun p=>r51 g a6 p a5 a4 a7
 have u9:=t fun p=>o456 g p u2 a3 a2
 have u10:=t fun p=>o553 g u2 a3 a2 p
 have u11:=f fun p=>o769 g p u2 a3 a2
 have u12:=f fun p=>o190 g u1 p u4
 have u13:=f fun p=>o390 g p u6 u5
 have u14:=f fun p=>o399 g p u6 u5
 have u15:=f fun p=>o445 g p a0 u7
 have u16:=f fun p=>o449 g a8 p u7
 have u17:=f fun p=>o450 g p a0 u7
 have u18:=t fun p=>o898 g u8 p u0 u3
 have u19:=t fun p=>o560 g u2 p u13 u12
 have u20:=f fun p=>o151 g p u1 u14
 have u21:=t fun p=>o598 g u11 p a6 u16
 have u22:=f fun p=>o1051 g p a1 a7 u17
 have u23:=t fun p=>o994 g u10 u20 u4 p
 have u24:=t fun p=>o855 g u21 p u0 u3
 have u25:=f fun p=>o1049 g u23 p a7 u17
 have u26:=f fun p=>o272 g u9 p u24
 have u27:=t fun p=>r80 g p u15 a8 u9 u26 u22 a4 a5 u25 a6 u16
 have u28:=t fun p=>o729 g u27 p a3 a2
 have u29:=f fun p=>o282 g u28 u19 p
 have u30:=f fun p=>o283 g u28 p u18
 have u31:=f fun p=>o925 g p a8 u29 u15
 o567 g u2 u30 u31 u22
private lemma r82 (g:Ctx):T g 11 12 13→F g 2 3 4→F g 9 11 12→F g 6 7 10→F g 3 4 9→F g 2 5 8→F g 5 8 11→F g 9 11 13→T g 6 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r57 g p a3 a6 a5
 have u8:=f fun p=>r81 g p a0 a4 a1 a5 a6 a7 a3 a8
 have u9:=t fun p=>o554 g u2 a1 a4 p
 have u10:=t fun p=>o555 g u2 a1 a4 p
 have u11:=t fun p=>o1054 g a8 u0 u3 p
 have u12:=t fun p=>o199 g u6 u5 p
 have u13:=f fun p=>o399 g p u6 u5
 have u14:=f fun p=>o419 g u6 u5 p
 have u15:=t fun p=>o240 g u11 a0 p
 have u16:=f fun p=>o151 g p u1 u13
 have u17:=f fun p=>o1093 g u7 p u14 u8
 have u18:=f fun p=>o422 g u6 p u15
 have u19:=t fun p=>o1011 g u9 u16 u4 p
 have u20:=t fun p=>o1065 g u19 u0 u18 p
 have u21:=t fun p=>o1067 g u19 a3 p u8
 have u22:=f fun p=>o429 g u12 u21 p
 have u23:=f fun p=>o1105 g u20 p u14 u22
 have u24:=t fun p=>o624 g p a2 u17 u23
 have u25:=t fun p=>o1024 g u10 p u17 u23
 have u26:=t fun p=>o780 g u24 u2 a1 p
 o388 g u26 u25 a0
private lemma r83 (g:Ctx):F g 9 11 13→T g 4 6 7→F g 6 7 10→F g 2 5 8→F g 5 8 11→F g 3 4 9→F g 2 4 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r57 g p a2 a4 a3
 have u12:=t fun p=>r79 g p a0 a2 a4 a3 a6 a1
 have u13:=f fun p=>o218 g u0 u6 p
 have u14:=f fun p=>o190 g u2 p u7
 have u15:=f fun p=>o228 g u8 p u6
 have u16:=t fun p=>o199 g u9 u8 p
 have u17:=f fun p=>o390 g p u9 u8
 have u18:=f fun p=>o399 g p u9 u8
 have u19:=f fun p=>o418 g u9 u8 p
 have u20:=f fun p=>o419 g u9 u8 p
 have u21:=f fun p=>r44 g p u11
 have u22:=t fun p=>o111 g u12 a1 p
 have u23:=f fun p=>o314 g p u12 a1
 have u24:=f fun p=>o328 g p u12 a1
 have u25:=f fun p=>o381 g u12 a1 p
 have u26:=f fun p=>o217 g u13 u6 p
 have u27:=f fun p=>o205 g a4 u15 p
 have u28:=t fun p=>o198 g u16 u8 p
 have u29:=t fun p=>o560 g u5 p u17 u14
 have u30:=f fun p=>o150 g p a1 u18
 have u31:=f fun p=>o386 g u22 p u8
 have u32:=f fun p=>o21 g u5 u23 p
 have u33:=t fun p=>o456 g p u5 u24 a5
 have u34:=t fun p=>o554 g u5 u24 a5 p
 have u35:=f fun p=>o335 g u29 p u28
 have u36:=f fun p=>o837 g u29 p a3 a4
 have u37:=t fun p=>o588 g u32 p u31 u1
 have u38:=t fun p=>o1011 g u34 u30 u7 p
 have u39:=t fun p=>o1015 g u34 u31 u1 p
 have u40:=f fun p=>o887 g u12 p u35 a4
 have u41:=f fun p=>o129 g u36 a4 p
 have u42:=f fun p=>o130 g u36 u27 p
 have u43:=t fun p=>o1070 g u38 u25 p u3
 have u44:=t fun p=>o1095 g u39 u19 p u3
 have u45:=t fun p=>o1014 g u34 u40 p u21
 have u46:=f fun p=>o359 g u37 p u43
 have u47:=f fun p=>o426 g u16 p u44
 have u48:=f fun p=>o159 g u18 u46 p
 have u49:=f fun p=>o1041 g u4 p a2 u47
 have u50:=t fun p=>o1013 g u34 u48 p u3
 have u51:=f fun p=>r82 g p u24 u49 a2 a5 a3 a4 a0 u45
 have u52:=t fun p=>o545 g p u49 u51 u3
 have u53:=t fun p=>o623 g p u49 u51 u3
 have u54:=t fun p=>o1016 g u34 p u51 u3
 have u55:=t fun p=>o780 g u53 u5 u24 p
 have u56:=t fun p=>o783 g u53 u5 p u41
 have u57:=t fun p=>o784 g u53 u5 p u42
 have u58:=t fun p=>o785 g u53 u32 p u40
 have u59:=t fun p=>o790 g u53 p a3 a4
 have u60:=t fun p=>o902 g u55 u54 p u47
 have u61:=t fun p=>o903 g u55 u54 p u19
 have u62:=f fun p=>o271 g u33 u59 p
 have u63:=f fun p=>o284 g p u56 u61
 have u64:=f fun p=>o68 g u57 p u62
 have u65:=t fun p=>o900 g u55 u54 u64 p
 have u66:=t fun p=>o212 g u65 u50 p
 have u67:=f fun p=>o445 g u66 p u10
 have u68:=t fun p=>o1067 g u38 a2 p u67
 have u69:=t fun p=>o1071 g u38 p u20 u67
 have u70:=f fun p=>o346 g p u60 u68
 have u71:=f fun p=>o353 g u58 p u69
 have u72:=f fun p=>o723 g p a1 u63 u70
 o752 g u52 u72 u71 u26
private lemma r84 (g:Ctx):F g 2 3 4→T g 11 12 13→F g 11 12 14→F g 9 11 12→F g 10 13 15→F g 6 8 12→T g 6 8 10→F g 3 4 9→False:=
 fun a0 a1 a2 a3 a4 _a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>o260 g a1 p a2
 have u8:=t fun p=>o554 g u2 a0 a7 p
 have u9:=t fun p=>o555 g u2 a0 a7 p
 have u10:=t fun p=>o189 g u1 u6 p
 have u11:=f fun p=>o419 g u6 u5 p
 have u12:=t fun p=>o697 g u0 u3 p u7
 have u13:=f fun p=>o398 g p u10 a6
 have u14:=t fun p=>o240 g u12 a1 p
 have u15:=t fun p=>o1011 g u8 u13 u4 p
 have u16:=f fun p=>o422 g u6 p u14
 have u17:=t fun p=>o1065 g u15 u0 u16 p
 have u18:=f fun p=>o1105 g u17 p u11 a4
 have u19:=t fun p=>o624 g p a3 a2 u18
 have u20:=t fun p=>o1024 g u9 p a2 u18
 have u21:=t fun p=>o780 g u19 u2 a0 p
 o388 g u21 u20 a1
private lemma r85 (g:Ctx):T g 7 11 12→T g 0 1 2→F g 10 13 14→T g 2 3 4→F g 2 4 6→F g 3 4 8→F g 2 3 9→F g 6 7 10→T g 8 11 12→T g 3 9 11→T g 2 9 11→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1119 g p
 have u2:=t fun p=>o1121 g p
 have u3:=t fun p=>o1123 g p
 have u4:=f fun p=>o408 g p a0 a11
 have u5:=f fun p=>o409 g p a8 a11
 have u6:=f fun p=>o431 g p a0 a11
 have u7:=t fun p=>o898 g a9 p u0 u1
 have u8:=f fun p=>o227 g u2 p u1
 have u9:=f fun p=>o399 g p u3 u2
 have u10:=f fun p=>o173 g u4 u8 p
 have u11:=f fun p=>o158 g u9 u4 p
 have u12:=t fun p=>o852 g a10 p u9 u6
 have u13:=t fun p=>o892 g a9 p u9 u6
 have u14:=f fun p=>o268 g a1 p u12
 r73 g a2 u14 a3 u7 u11 u13 a4 a5 u5 u10 a6 a7 a8
private lemma r86 (g:Ctx):T g 0 1 2→F g 2 4 6→F g 10 13 14→T g 2 3 4→F g 3 4 8→F g 2 3 9→F g 6 7 10→T g 8 11 12→T g 3 9 11→T g 2 9 11→T g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>r85 g p a0 a2 a3 a1 a4 a5 a6 a7 a8 a9 a10
 have u8:=t fun p=>o633 g a1 p u0 u1
 have u9:=f fun p=>o218 g u0 u3 p
 have u10:=f fun p=>o190 g u2 p u4
 have u11:=f fun p=>o399 g p u6 u5
 have u12:=f fun p=>o419 g u6 u5 p
 have u13:=f fun p=>o150 g p u8 u11
 have u14:=f fun p=>o157 g u11 u10 p
 have u15:=f fun p=>o1093 g a7 p u12 a2
 have u16:=f fun p=>o152 g u14 u4 p
 have u17:=f fun p=>o1068 g p u9 u7 u15
 have u18:=t fun p=>o583 g p a1 u16 u17
 have u19:=t fun p=>o630 g p u13 u4 u17
 o268 g a0 u18 u19
private lemma r87 (g:Ctx):T g 4 9 11→F g 6 7 10→F g 5 8 11→F g 2 5 8→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=f fun p=>o848 g p a0 a3 a2
 have u11:=t fun p=>r55 g p a1 a3 a2
 have u12:=t fun p=>r57 g p a1 a2 a3
 have u13:=t fun p=>o1038 g u3 u0 u1 p
 have u14:=f fun p=>o218 g u0 u5 p
 have u15:=t fun p=>o984 g a0 p u0 u5
 have u16:=f fun p=>o190 g u2 p u6
 have u17:=t fun p=>o189 g u2 u8 p
 have u18:=t fun p=>o199 g u8 u7 p
 have u19:=f fun p=>o302 g p u8 u7
 have u20:=f fun p=>o390 g p u8 u7
 have u21:=f fun p=>o399 g p u8 u7
 have u22:=f fun p=>o418 g u8 u7 p
 have u23:=f fun p=>o419 g u8 u7 p
 have u24:=f fun p=>o841 g p u11 a3 a2
 have u25:=f fun p=>r44 g p u12
 have u26:=f fun p=>o217 g u14 u5 p
 have u27:=t fun p=>o198 g u18 u7 p
 have u28:=f fun p=>o17 g p u2 u19
 have u29:=f fun p=>o127 g u20 u16 p
 have u30:=t fun p=>o560 g u4 p u20 u16
 have u31:=f fun p=>o157 g u21 u16 p
 have u32:=f fun p=>o28 g u4 u24 p
 have u33:=t fun p=>o643 g a3 a2 p u25
 have u34:=f fun p=>o124 g u29 u6 p
 have u35:=f fun p=>o335 g u30 p u27
 have u36:=f fun p=>o152 g u31 u6 p
 have u37:=t fun p=>o235 g u13 u33 p
 have u38:=f fun p=>o888 g p a0 u35 a2
 have u39:=f fun p=>o452 g u37 p u9
 have u40:=t fun p=>r83 g p u15 a1 a3 a2 u38 u10
 have u41:=t fun p=>o540 g u28 u6 p u39
 have u42:=t fun p=>o1008 g a0 u40 p u23
 have u43:=t fun p=>o1046 g u3 u40 a1 p
 have u44:=t fun p=>o1047 g u3 u40 p u23
 have u45:=t fun p=>o1089 g u13 u40 u22 p
 have u46:=t fun p=>o222 g u41 u40 p
 have u47:=f fun p=>o428 g u18 u43 p
 have u48:=f fun p=>o429 g u18 u43 p
 have u49:=f fun p=>o426 g u18 p u45
 have u50:=f fun p=>o1093 g u12 p u23 u47
 have u51:=f fun p=>o1041 g u3 p a1 u49
 have u52:=t fun p=>o246 g u51 p u40
 have u53:=t fun p=>o247 g u51 p u40
 have u54:=t fun p=>o597 g u32 p u51 u50
 have u55:=t fun p=>o237 g u37 u52 p
 have u56:=f fun p=>o414 g u17 p u55
 have u57:=t fun p=>r84 g p u53 u50 u51 u48 u56 u44 u38
 have u58:=f fun p=>o328 g u57 p u15
 have u59:=f fun p=>o332 g u57 p u42
 have u60:=t fun p=>o895 g u11 u58 p u26
 have u61:=f fun p=>o353 g p u60 u44
 have u62:=f fun p=>r86 g p u61 u47 u57 u59 u24 a1 u12 u11 u54 u53
 have u63:=t fun p=>o459 g u62 u4 p u34
 have u64:=t fun p=>o463 g u62 u4 u24 p
 have u65:=t fun p=>o464 g u62 u4 u24 p
 have u66:=f fun p=>o343 g u63 p u46
 have u67:=t fun p=>o949 g u64 u58 u36 p
 have u68:=t fun p=>o958 g u64 u66 p u50
 r77 g u53 u62 u65 u51 u12 u67 a1 u68
private lemma r88 (g:Ctx):F g 0 1 2→F g 4 9 11→T g 8 11 12→T g 3 9 11→F g 6 7 10→F g 2 3 9→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r44 g p a2
 have u9:=t fun p=>o1038 g u2 u0 u1 p
 have u10:=t fun p=>o458 g a0 u3 a6 p
 have u11:=f fun p=>o739 g p a0 u3 a5
 have u12:=t fun p=>o898 g a3 p u0 u4
 have u13:=t fun p=>o199 g u7 u6 p
 have u14:=f fun p=>o390 g p u7 u6
 have u15:=f fun p=>o419 g u7 u6 p
 have u16:=t fun p=>o536 g u11 a1 p u8
 have u17:=f fun p=>o122 g p u12 u14
 have u18:=t fun p=>o1046 g u2 u16 a4 p
 have u19:=t fun p=>o944 g u10 u17 u5 p
 have u20:=f fun p=>o428 g u13 u18 p
 have u21:=f fun p=>o429 g u13 u18 p
 have u22:=t fun p=>o1064 g u19 u0 u4 p
 have u23:=f fun p=>o1090 g u9 p u15 u20
 have u24:=f fun p=>o1103 g u22 p u15 u21
 o537 g u11 a1 u23 u24
private lemma r89 (g:Ctx):T g 6 9 14→T g 12 14 15→F g 7 8 12→F g 6 7 10→F g 10 13 14→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1121 g p
 have u2:=t fun p=>o1123 g p
 have u3:=t fun p=>o1067 g a0 a3 p a4
 have u4:=t fun p=>o1065 g a0 u0 a2 p
 have u5:=t fun p=>o199 g u2 u1 p
 have u6:=f fun p=>o419 g u2 u1 p
 have u7:=f fun p=>o429 g u5 u3 p
 o1105 g u4 a1 u6 u7
private lemma r90 (g:Ctx):T g 11 12 13→F g 10 13 14→F g 6 7 10→F g 4 9 11→F g 5 8 11→F g 4 5 8→F g 2 3 4→T g 8 11 12→T g 3 6 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1115 g p
 have u1:=t fun p=>o1117 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>o241 g a7 a0 p
 have u7:=f fun p=>o453 g a7 a0 p
 have u8:=f fun p=>o446 g u1 p a0
 have u9:=f fun p=>o190 g u0 p u3
 have u10:=t fun p=>o199 g u5 u4 p
 have u11:=f fun p=>o302 g p u5 u4
 have u12:=f fun p=>o390 g p u5 u4
 have u13:=f fun p=>o419 g u5 u4 p
 have u14:=t fun p=>o240 g u6 a0 p
 have u15:=t fun p=>o234 g p u8 a7
 have u16:=f fun p=>o17 g p u0 u11
 have u17:=f fun p=>o122 g p a8 u12
 have u18:=f fun p=>o127 g u12 u9 p
 have u19:=f fun p=>o1093 g a7 p u13 a1
 have u20:=f fun p=>o422 g u5 p u14
 have u21:=f fun p=>o1092 g u15 p u13 a1
 have u22:=f fun p=>o124 g u18 u3 p
 have u23:=t fun p=>o615 g p a3 u8 u19
 have u24:=t fun p=>o688 g a3 u8 u19 p
 have u25:=t fun p=>o538 g u16 u3 p u21
 have u26:=t fun p=>o773 g u23 u2 p u22
 have u27:=f fun p=>r89 g p u24 u20 a2 a1
 have u28:=f fun p=>o283 g p u26 a8
 have u29:=f fun p=>o944 g p u17 u3 u27
 have u30:=t fun p=>o507 g u28 a6 u29 p
 have u31:=t fun p=>r47 g a3 u25 u7 p a4 a5 u28 u29 u8 u19
 have u32:=t fun p=>o1031 g u30 a3 u8 p
 have u33:=t fun p=>o1046 g u1 u31 a2 p
 have u34:=t fun p=>o1099 g a7 u32 u13 p
 o429 g u10 u33 u34
private lemma r91 (g:Ctx):T g 7 10 12→F g 2 3 4→F g 4 9 11→T g 8 11 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>o1038 g u4 u0 u1 p
 have u10:=f fun p=>o190 g u2 p u6
 have u11:=t fun p=>o199 g u8 u7 p
 have u12:=f fun p=>o390 g p u8 u7
 have u13:=f fun p=>o418 g u8 u7 p
 have u14:=f fun p=>o197 g u8 p u10
 have u15:=t fun p=>o198 g u11 u7 p
 have u16:=f fun p=>o426 g u11 a0 p
 have u17:=f fun p=>o427 g u11 a0 p
 have u18:=t fun p=>o560 g u5 p u12 u10
 have u19:=f fun p=>o1089 g u9 p u13 u16
 have u20:=f fun p=>o1095 g p u13 u16 u3
 have u21:=f fun p=>o1101 g a3 p u13 u17
 have u22:=f fun p=>o335 g u18 p u15
 have u23:=f fun p=>o1032 g p a2 u19 u21
 have u24:=f fun p=>o945 g p u22 u14 u20
 o558 g u5 a1 u24 u23
private lemma r92 (g:Ctx):F g 6 7 10→F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r38 g p
 have u12:=t fun p=>r55 g p a0 a1 a2
 have u13:=t fun p=>r57 g p a0 a2 a1
 have u14:=f fun p=>r87 g p a0 a2 a1
 have u15:=t fun p=>o1038 g u4 u0 u1 p
 have u16:=f fun p=>o190 g u2 p u7
 have u17:=t fun p=>o199 g u10 u8 p
 have u18:=f fun p=>o302 g p u10 u8
 have u19:=f fun p=>o390 g p u10 u8
 have u20:=f fun p=>o841 g p u12 a1 a2
 have u21:=t fun p=>o898 g u12 p u0 u6
 have u22:=f fun p=>r44 g p u13
 have u23:=t fun p=>o119 g p u14 u12
 have u24:=f fun p=>o176 g p u15 u14
 have u25:=t fun p=>o198 g u17 u8 p
 have u26:=f fun p=>o17 g p u2 u18
 have u27:=f fun p=>o123 g p u2 u19
 have u28:=f fun p=>o127 g u19 u16 p
 have u29:=t fun p=>o560 g u5 p u19 u16
 have u30:=t fun p=>o643 g a1 a2 p u22
 have u31:=f fun p=>o836 g p u23 a1 a2
 have u32:=t fun p=>o118 g p u24 u23
 have u33:=f fun p=>o124 g u28 u7 p
 have u34:=f fun p=>o335 g u29 p u25
 have u35:=f fun p=>o22 g u5 u31 p
 have u36:=t fun p=>r88 g p u14 u13 u12 a0 u20 u31
 have u37:=f fun p=>r91 g p u31 u14 u30
 have u38:=f fun p=>o109 g u32 p u34
 have u39:=f fun p=>o1041 g u4 p a0 u37
 have u40:=f fun p=>o182 g u14 u39 p
 have u41:=t fun p=>o589 g u35 p u14 u39
 have u42:=t fun p=>o687 g u14 u39 p u3
 have u43:=t fun p=>o831 g u41 p u0 u1
 have u44:=f fun p=>o453 g u13 u42 p
 have u45:=t fun p=>r90 g u42 p a0 u14 a2 u38 u31 u13 u21
 have u46:=f fun p=>o272 g u36 p u43
 have u47:=f fun p=>o428 g u17 p u45
 have u48:=f fun p=>o445 g p u45 u11
 have u49:=f fun p=>o1046 g u4 p a0 u47
 have u50:=f fun p=>o1051 g p u42 a0 u47
 have u51:=f fun p=>o183 g u14 u49 p
 have u52:=t fun p=>o617 g p u14 u49 u22
 have u53:=f fun p=>o1020 g p u14 u49 u22
 have u54:=f fun p=>o726 g p u52 u26 u7
 have u55:=t fun p=>o773 g u52 u5 p u33
 have u56:=t fun p=>o774 g u52 p u9 u7
 have u57:=t fun p=>o556 g u5 u31 p u53
 have u58:=f fun p=>o283 g p u55 u21
 have u59:=f fun p=>o838 g u55 p a1 a2
 have u60:=f fun p=>o271 g u36 u56 p
 have u61:=t fun p=>o917 g u57 u27 u7 p
 have u62:=f fun p=>o1049 g u61 p a0 u47
 have u63:=f fun p=>o184 g u51 u62 p
 have u64:=f fun p=>o1033 g p u40 u62 u44
 have u65:=t fun p=>o492 g u54 p u63 u3
 have u66:=t fun p=>o507 g u58 u31 p u64
 have u67:=t fun p=>o806 g u65 u46 p u50
 have u68:=t fun p=>o946 g u66 u59 p u22
 o876 g u67 u68 u60 u48
private lemma r93 (g:Ctx):F g 9 11 12→T g 1 4 6→F g 2 3 6→F g 5 10 13→T g 9 11 13→F g 4 9 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>o1115 g p
 have u1:=t fun p=>o1117 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=f fun p=>o371 g p u1 a4
 have u7:=f fun p=>o393 g p u1 a4
 have u8:=f fun p=>o190 g u0 p u3
 have u9:=f fun p=>o390 g p u5 u4
 have u10:=f fun p=>o72 g a2 u6 p
 have u11:=f fun p=>o773 g p u2 a2 u7
 have u12:=t fun p=>o560 g u2 p u9 u8
 have u13:=t fun p=>o568 g u2 u10 p a0
 have u14:=t fun p=>o490 g p u11 a5 a0
 have u15:=t fun p=>o932 g u13 a4 p a3
 have u16:=t fun p=>o710 g u14 a1 p a2
 o282 g u16 u12 u15
private lemma r94 (g:Ctx):F g 2 3 4→F g 5 10 12→F g 5 10 13→T g 6 7 10→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>o216 g u0 p a3
 have u10:=f fun p=>o215 g u0 u1 p
 have u11:=f fun p=>o389 g p u2 a3
 have u12:=f fun p=>o397 g p u2 a3
 have u13:=t fun p=>o1038 g u4 u0 u1 p
 have u14:=f fun p=>o214 g u10 u1 p
 have u15:=f fun p=>o125 g u11 u7 p
 have u16:=t fun p=>o559 g u5 p u11 u7
 have u17:=f fun p=>o153 g u12 u7 p
 have u18:=f fun p=>o124 g u15 u7 p
 have u19:=f fun p=>o152 g u17 u7 p
 have u20:=t fun p=>o550 g u5 a0 p u19
 have u21:=f fun p=>o380 g u20 p a3
 have u22:=f fun p=>o383 g u20 p u9
 have u23:=t fun p=>o613 g p u21 u0 u1
 have u24:=t fun p=>o682 g u21 u0 u6 p
 have u25:=f fun p=>o984 g p u21 u0 u6
 have u26:=f fun p=>r44 g p u24
 have u27:=t fun p=>o552 g u5 a0 p u25
 have u28:=t fun p=>o886 g u27 p u0 u1
 have u29:=f fun p=>o337 g p u28 a3
 have u30:=t fun p=>o561 g u5 u29 p u14
 have u31:=f fun p=>o773 g p u5 u29 u18
 have u32:=t fun p=>o617 g u31 u25 p u26
 have u33:=t fun p=>r93 g p u23 u29 a2 u32 u25
 have u34:=t fun p=>o1040 g u4 u33 u0 p
 have u35:=f fun p=>o422 g u8 u34 p
 have u36:=t fun p=>o684 g u22 p u35 u3
 have u37:=f fun p=>o1091 g u13 p u35 u3
 have u38:=t fun p=>o906 g u30 u36 p a1
 have u39:=t fun p=>o491 g p u31 u25 u37
 have u40:=f fun p=>o282 g p u16 u38
 o710 g u39 u23 u40 u29
private lemma r95 (g:Ctx):T g 0 1 2→T g 1 3 4→T g 6 7 10→F g 4 9 11→F g 9 11 14→T g 2 5 10→T g 2 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1122 g p
 have u4:=f fun p=>o271 g a0 p a5
 have u5:=f fun p=>o268 g a0 p a6
 have u6:=f fun p=>o168 g p u2 a3
 have u7:=f fun p=>o762 g a1 p u4 u3
 have u8:=t fun p=>o590 g u5 p a3 a4
 have u9:=f fun p=>o169 g p u2 u6
 have u10:=t fun p=>o648 g u7 p u0 u1
 have u11:=t fun p=>o87 g p u9 u8
 o351 g u11 u10 a2
private lemma r96 (g:Ctx):T g 7 8 12→F g 4 9 11→T g 6 7 10→F g 5 10 12→T g 9 11 13→F g 3 4 9→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>o397 g p u2 a2
 have u10:=f fun p=>o168 g p u4 a1
 have u11:=f fun p=>o324 g p u4 a4
 have u12:=f fun p=>o371 g p u4 a4
 have u13:=t fun p=>o1038 g u4 u0 u1 p
 have u14:=t fun p=>o201 g u8 a0 p
 have u15:=f fun p=>o422 g u8 a0 p
 have u16:=f fun p=>o1091 g u13 p u15 u3
 have u17:=t fun p=>o527 g p a5 a1 u16
 have u18:=t fun p=>o570 g u5 p a6 u16
 have u19:=t fun p=>o603 g p a5 a1 u16
 have u20:=t fun p=>o662 g a5 a1 u16 p
 have u21:=t fun p=>o72 g p u12 u18
 have u22:=t fun p=>o826 g u18 p u9 u7
 have u23:=t fun p=>o830 g u18 p u0 u1
 have u24:=f fun p=>o337 g u21 p a2
 have u25:=f fun p=>o310 g p u23 a2
 have u26:=t fun p=>o667 g u24 u0 u6 p
 have u27:=f fun p=>o40 g u25 u11 p
 have u28:=t fun p=>o1104 g u26 u20 u15 p
 have u29:=f fun p=>o433 g u14 p u28
 have u30:=t fun p=>o669 g u24 p u29 u3
 have u31:=t fun p=>o862 g u23 u30 p a3
 have u32:=f fun p=>r95 g p u19 a2 a1 u16 u31 u22
 have u33:=t fun p=>o476 g u32 u27 p u16
 have u34:=f fun p=>o711 g u17 p u32 u25
 have u35:=t fun p=>o93 g p a1 u33
 have u36:=t fun p=>o648 g u34 p u0 u1
 have u37:=t fun p=>o89 g p u10 u35
 o351 g u37 u36 a2
private lemma r97 (g:Ctx):F g 0 1 2→T g 9 12 14→F g 7 13 14→F g 4 9 11→F g 1 2 6→T g 0 3 4→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1120 g p
 have u4:=f fun p=>o1122 g p
 have u5:=f fun p=>o711 g a5 p a0 a4
 have u6:=f fun p=>o168 g p u2 a3
 have u7:=f fun p=>o96 g u4 u3 p
 have u8:=t fun p=>o648 g u5 p u0 u1
 have u9:=f fun p=>o95 g u7 u3 p
 have u10:=f fun p=>o41 g a4 u9 p
 have u11:=t fun p=>o471 g a0 a4 u9 p
 have u12:=t fun p=>o475 g a0 u10 p a6
 have u13:=t fun p=>o1059 g u11 a1 p a2
 have u14:=t fun p=>o93 g p a3 u12
 have u15:=f fun p=>o352 g p u8 u13
 o89 g u15 u6 u14
private lemma r98 (g:Ctx):F g 4 9 11→T g 9 11 13→T g 6 7 10→F g 5 10 12→F g 5 10 13→F g 3 4 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=t fun p=>r94 g p a3 a4 a2
 have u11:=f fun p=>o119 g a5 a0 p
 have u12:=f fun p=>o397 g p u2 a2
 have u13:=f fun p=>o371 g p u3 a1
 have u14:=t fun p=>o1045 g u3 a1 u0 p
 have u15:=f fun p=>o823 g u10 p u7 u6
 have u16:=t fun p=>o203 g u8 u14 p
 have u17:=f fun p=>r96 g p a0 a2 a3 a1 u15 u11
 have u18:=f fun p=>o434 g u16 p u9
 have u19:=f fun p=>o1040 g u3 p u0 u17
 have u20:=f fun p=>o182 g a0 u19 p
 have u21:=t fun p=>o526 g p u15 a0 u19
 have u22:=t fun p=>o568 g u4 p u11 u19
 have u23:=t fun p=>o602 g p u15 a0 u19
 have u24:=t fun p=>o659 g u15 a0 u19 p
 have u25:=t fun p=>o72 g p u13 u22
 have u26:=t fun p=>o826 g u22 p u12 u6
 have u27:=t fun p=>o830 g u22 p u0 u1
 have u28:=f fun p=>o337 g u25 p a2
 have u29:=t fun p=>o104 g u27 a2 p
 have u30:=f fun p=>o310 g p u27 a2
 have u31:=t fun p=>o666 g u28 u0 u5 p
 have u32:=t fun p=>o103 g u29 a2 p
 have u33:=f fun p=>o454 g u31 u24 p
 have u34:=t fun p=>o663 g u15 u20 p u33
 have u35:=t fun p=>r97 g p u34 u18 a0 u30 u21 u19
 have u36:=f fun p=>o268 g u35 p u26
 have u37:=f fun p=>o273 g u35 p u32
 have u38:=t fun p=>o589 g u36 p a0 u19
 have u39:=t fun p=>o86 g p u13 u38
 have u40:=f fun p=>o351 g u39 p a2
 have u41:=t fun p=>o648 g p u40 u0 u1
 have u42:=f fun p=>o275 g p u23 u41
 have u43:=t fun p=>o762 g u23 u41 p u7
 have u44:=t fun p=>o484 g u42 p u11 u19
 have u45:=f fun p=>o271 g u35 u43 p
 have u46:=t fun p=>o772 g u44 u37 p u1
 o878 g u46 u14 u45 a4
private lemma r99 (g:Ctx):F g 3 6 7→F g 9 11 12→F g 2 4 6→T g 4 5 10→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>o604 g p a0 u0 u1
 have u9:=f fun p=>o898 g p a0 u0 u4
 have u10:=f fun p=>o190 g u2 p u5
 have u11:=f fun p=>o399 g p u7 u6
 have u12:=t fun p=>o568 g u3 p u9 a1
 have u13:=f fun p=>o157 g u11 u10 p
 have u14:=t fun p=>o827 g u12 p u11 u10
 have u15:=f fun p=>o152 g u13 u5 p
 have u16:=f fun p=>o285 g p u14 a3
 have u17:=f fun p=>o304 g p u14 a3
 have u18:=f fun p=>o708 g p u8 u16 a2
 have u19:=f fun p=>o770 g p u17 a2 u15
 o484 g u18 u19 u9 a1
private lemma r100 (g:Ctx):T g 3 9 11→T g 0 1 2→F g 3 4 5→F g 5 8 11→F g 4 10 13→T g 9 11 13→F g 5 10 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1120 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=t fun p=>o893 g a0 a2 p a3
 have u6:=t fun p=>o931 g a0 a5 p a4
 have u7:=t fun p=>o932 g a0 a5 p a6
 have u8:=f fun p=>o190 g u0 p u2
 have u9:=t fun p=>o199 g u4 u3 p
 have u10:=f fun p=>o390 g p u4 u3
 have u11:=f fun p=>o399 g p u4 u3
 have u12:=t fun p=>o198 g u9 u3 p
 have u13:=t fun p=>o560 g u1 p u10 u8
 have u14:=f fun p=>o151 g p u0 u11
 have u15:=f fun p=>o349 g p u5 u12
 have u16:=t fun p=>o69 g u13 u7 p
 have u17:=t fun p=>o577 g p u15 u14 u2
 have u18:=t fun p=>o62 g u16 u6 p
 o269 g a1 u17 u18
private lemma r101 (g:Ctx):F g 2 3 9→F g 3 9 11→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>o1038 g u3 u0 u1 p
 have u7:=t fun p=>o568 g u4 a0 a1 p
 have u8:=t fun p=>o570 g u4 a0 a1 p
 have u9:=t fun p=>o1040 g u3 u7 u0 p
 have u10:=t fun p=>o1091 g u6 u8 p u2
 o422 g u5 u9 u10
private lemma r102 (g:Ctx):F g 3 9 11→F g 2 4 6→T g 4 5 10→T g 6 7 10→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r101 g p a0
 have u8:=f fun p=>o397 g p u2 a3
 have u9:=f fun p=>o133 g p u4 a0
 have u10:=t fun p=>o1038 g u4 u0 u1 p
 have u11:=f fun p=>o153 g u8 u5 p
 have u12:=t fun p=>o826 g u7 p u8 u5
 have u13:=f fun p=>o134 g p u4 u9
 have u14:=f fun p=>o152 g u11 u5 p
 have u15:=f fun p=>o285 g p u12 a2
 have u16:=f fun p=>o304 g p u12 a2
 have u17:=t fun p=>o73 g p u13 u7
 have u18:=f fun p=>o770 g p u16 a1 u14
 have u19:=f fun p=>o337 g u17 p a3
 have u20:=t fun p=>o604 g p u19 u0 u1
 have u21:=t fun p=>r99 g u19 p a1 a2
 have u22:=f fun p=>o708 g p u20 u15 a1
 have u23:=t fun p=>o1040 g u4 u21 u0 p
 have u24:=t fun p=>o485 g u22 u18 a0 p
 have u25:=f fun p=>o422 g u6 u23 p
 o1091 g u10 u24 u25 u3
private lemma r103 (g:Ctx):T g 9 11 13→F g 4 10 13→F g 5 8 11→T g 6 7 10→F g 5 10 13→F g 5 10 12→F g 3 4 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1117 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>r94 g p a5 a4 a3
 have u5:=t fun p=>r98 g p a0 a3 a5 a4 a6
 have u6:=f fun p=>o393 g p u1 a0
 have u7:=t fun p=>o984 g u5 p u0 u3
 have u8:=t fun p=>o1007 g u5 a0 p a4
 have u9:=f fun p=>o351 g p u7 a3
 have u10:=f fun p=>o327 g u4 p u8
 have u11:=t fun p=>r102 g p u9 u8 a3
 have u12:=t fun p=>o898 g u11 p u0 u3
 have u13:=f fun p=>r100 g u11 p u10 a2 a1 a0 a4
 have u14:=f fun p=>o337 g p u12 a3
 o459 g u13 u2 u14 u6
private lemma r104 (g:Ctx):T g 2 4 5→F g 2 4 7→F g 9 11 13→F g 2 3 6→F g 5 10 13→T g 2 3 4→T g 3 9 11→F g 5 8 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>o52 g a5 a0 p
 have u8:=f fun p=>o218 g u0 u2 p
 have u9:=t fun p=>o199 g u6 u4 p
 have u10:=f fun p=>o824 g u7 p u5 u3
 have u11:=t fun p=>o198 g u9 u4 p
 have u12:=f fun p=>o124 g u10 u3 p
 have u13:=f fun p=>o349 g a0 p u11
 have u14:=t fun p=>o459 g p u1 a3 u12
 have u15:=t fun p=>o562 g u1 a3 u12 p
 have u16:=t fun p=>o564 g u1 a3 u12 p
 have u17:=t fun p=>o893 g a6 p u13 a7
 have u18:=f fun p=>o268 g u14 p a0
 have u19:=t fun p=>o1043 g u15 u0 u2 p
 have u20:=f fun p=>o280 g p a5 u17
 have u21:=f fun p=>o327 g a5 u17 p
 have u22:=f fun p=>r44 g p u19
 have u23:=f fun p=>o730 g p u20 a3 u12
 have u24:=t fun p=>o1069 g u16 u8 p u22
 have u25:=t fun p=>o495 g u23 p a2 u22
 have u26:=f fun p=>o1005 g p u24 u21 a4
 o786 g u25 u18 a1 u26
private lemma r105 (g:Ctx):T g 3 9 11→F g 9 11 13→F g 4 10 13→F g 5 8 11→F g 4 10 12→F g 5 10 13→T g 2 3 4→F g 2 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=f fun p=>o836 g a6 p a7 a3
 have u11:=f fun p=>o841 g p a0 a7 a3
 have u12:=t fun p=>r92 g p a7 a3
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=t fun p=>o898 g a0 p u0 u5
 have u15:=f fun p=>o190 g u2 p u6
 have u16:=f fun p=>o228 g u7 p u5
 have u17:=t fun p=>o199 g u8 u7 p
 have u18:=f fun p=>o302 g p u8 u7
 have u19:=f fun p=>o390 g p u8 u7
 have u20:=f fun p=>o399 g p u8 u7
 have u21:=t fun p=>o119 g u10 p a0
 have u22:=t fun p=>o216 g u0 p u12
 have u23:=f fun p=>o397 g p u2 u12
 have u24:=f fun p=>o217 g u13 u5 p
 have u25:=t fun p=>o131 g u14 u12 p
 have u26:=f fun p=>o316 g p u14 u12
 have u27:=f fun p=>o337 g p u14 u12
 have u28:=f fun p=>o205 g a3 u16 p
 have u29:=t fun p=>o198 g u17 u7 p
 have u30:=f fun p=>o20 g u18 u15 p
 have u31:=f fun p=>o127 g u19 u15 p
 have u32:=t fun p=>o560 g u4 p u19 u15
 have u33:=t fun p=>o984 g u21 p u0 u5
 have u34:=t fun p=>o132 g u25 u22 p
 have u35:=f fun p=>o24 g u4 u26 p
 have u36:=f fun p=>o18 g u30 u6 p
 have u37:=f fun p=>o124 g u31 u6 p
 have u38:=f fun p=>o837 g u32 p a7 a3
 have u39:=t fun p=>o164 g u33 u12 p
 have u40:=t fun p=>o595 g u35 p u0 u1
 have u41:=t fun p=>o459 g p u4 u27 u37
 have u42:=t fun p=>o562 g u4 u27 u37 p
 have u43:=t fun p=>o563 g u4 u27 u37 p
 have u44:=t fun p=>o564 g u4 u27 u37 p
 have u45:=f fun p=>o129 g u38 a3 p
 have u46:=f fun p=>o130 g u38 u28 p
 have u47:=t fun p=>o163 g u39 u12 p
 have u48:=f fun p=>o289 g p u40 u12
 have u49:=t fun p=>o1043 g u42 u0 u5 p
 have u50:=f fun p=>o448 g u43 p u9
 have u51:=f fun p=>o331 g a6 p u47
 have u52:=f fun p=>o8 g u48 u36 p
 have u53:=f fun p=>r44 g p u49
 have u54:=t fun p=>o573 g u4 u11 p u50
 have u55:=t fun p=>o897 g a0 u51 p u5
 have u56:=t fun p=>o524 g u52 p a1 u53
 have u57:=t fun p=>o1069 g u44 u13 p u53
 have u58:=f fun p=>o357 g p u55 u7
 have u59:=f fun p=>r104 g p u58 a1 u27 a5 a6 a0 a3
 have u60:=f fun p=>o53 g u32 p u59
 have u61:=t fun p=>o577 g p u59 u23 u6
 have u62:=t fun p=>o853 g u56 u59 p a3
 have u63:=t fun p=>o935 g u54 u60 u20 p
 have u64:=f fun p=>o269 g u41 u61 p
 have u65:=f fun p=>o297 g p u62 u29
 have u66:=f fun p=>o434 g u63 p u9
 have u67:=f fun p=>o875 g u40 p u64 a2
 have u68:=f fun p=>o732 g p u65 u23 u6
 have u69:=f fun p=>o1059 g u42 p u67 u66
 have u70:=t fun p=>o495 g u68 p a1 u53
 have u71:=t fun p=>o571 g u4 u11 p u69
 have u72:=t fun p=>o783 g u70 u4 p u45
 have u73:=t fun p=>o784 g u70 u4 p u46
 have u74:=t fun p=>o791 g u70 u35 p u24
 have u75:=f fun p=>o284 g p u72 u34
 have u76:=f fun p=>o62 g u73 p u64
 have u77:=f fun p=>o863 g u74 p u64 a4
 have u78:=f fun p=>o933 g u71 p u76 a2
 have u79:=t fun p=>o1072 g u44 u77 p u3
 have u80:=t fun p=>r65 g u59 u75 u53 a1 p u77 u56 a3 u14
 have u81:=t fun p=>r61 g u61 u41 p u78 a1 u53 u79 u75 a2 u57 u56 a3 u14
 o454 g u49 u80 u81
private lemma r106 (g:Ctx):T g 10 13 14→F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r38 g p
 have u12:=t fun p=>r92 g p a1 a2
 have u13:=t fun p=>o257 g p u3 a0
 have u14:=f fun p=>o850 g p u4 a1 a2
 have u15:=f fun p=>o190 g u2 p u7
 have u16:=f fun p=>o399 g p u10 u8
 have u17:=f fun p=>o412 g p a0 u11
 have u18:=f fun p=>o445 g p a0 u11
 have u19:=f fun p=>o397 g p u2 u12
 have u20:=t fun p=>o258 g p u3 u13
 have u21:=f fun p=>o157 g u16 u15 p
 have u22:=f fun p=>o187 g p u20 u17
 have u23:=f fun p=>o213 g p u20 u18
 have u24:=f fun p=>o152 g u21 u7 p
 have u25:=t fun p=>r94 g p u23 u18 u12
 have u26:=f fun p=>o823 g u25 p u9 u7
 have u27:=f fun p=>o836 g u25 p a1 a2
 have u28:=f fun p=>r103 g p u17 a2 u12 u18 u23 u27
 have u29:=f fun p=>r105 g p u28 u17 a2 u22 u18 u25 a1
 have u30:=t fun p=>o569 g u5 p u29 u28
 have u31:=t fun p=>o72 g p u14 u30
 have u32:=t fun p=>o826 g u30 p u19 u7
 have u33:=t fun p=>o830 g u30 p u0 u1
 have u34:=f fun p=>o337 g u31 p u12
 have u35:=f fun p=>o310 g p u33 u12
 have u36:=t fun p=>o666 g u34 u0 u6 p
 have u37:=f fun p=>r44 g p u36
 have u38:=t fun p=>o532 g p u29 u28 u37
 have u39:=t fun p=>o609 g p u29 u28 u37
 have u40:=t fun p=>o661 g u26 p u28 u37
 have u41:=t fun p=>o734 g u38 p u35 u14
 have u42:=t fun p=>o984 g u40 p u0 u6
 have u43:=f fun p=>o268 g u41 p u32
 have u44:=f fun p=>o351 g p u42 u12
 o770 g u39 u43 u44 u24
private lemma r107 (g:Ctx):F g 9 11 13→F g 1 2 4→T g 6 7 10→F g 11 13 14→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o532 g p a4 a0 a3
 have u7:=t fun p=>o609 g p a4 a0 a3
 have u8:=f fun p=>o397 g p u2 a2
 have u9:=f fun p=>o133 g p u3 a4
 have u10:=f fun p=>o153 g u8 u5 p
 have u11:=f fun p=>o134 g p u3 u9
 have u12:=f fun p=>o152 g u10 u5 p
 have u13:=t fun p=>o11 g p u11 u6
 have u14:=t fun p=>o770 g u7 a1 p u12
 have u15:=f fun p=>o295 g u13 p a2
 have u16:=f fun p=>o351 g u14 p a2
 have u17:=f fun p=>o886 g p u15 u0 u1
 have u18:=f fun p=>o984 g p u16 u0 u4
 o661 g u17 u18 a0 a3
private lemma r108 (g:Ctx):T g 4 9 11→F g 1 2 4→F g 11 12 14→F g 9 11 14→F g 3 9 11→T g 6 7 10→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>o693 g u0 u1 p a3
 have u10:=f fun p=>o397 g p u2 a5
 have u11:=f fun p=>o261 g a2 u3 p
 have u12:=t fun p=>o984 g a0 p u0 u5
 have u13:=f fun p=>o418 g u8 u7 p
 have u14:=f fun p=>o153 g u10 u6 p
 have u15:=t fun p=>r107 g p a1 a5 u11 a4
 have u16:=f fun p=>o351 g p u12 a5
 have u17:=f fun p=>o152 g u14 u6 p
 have u18:=t fun p=>o1089 g u9 u15 u13 p
 have u19:=f fun p=>r102 g a4 u16 p a5
 have u20:=t fun p=>o583 g a1 u16 u17 p
 have u21:=f fun p=>o770 g p a1 u16 u17
 have u22:=t fun p=>o1064 g u20 u0 u5 p
 have u23:=t fun p=>o607 g u21 a4 p a2
 have u24:=t fun p=>o610 g u21 a4 a3 p
 have u25:=t fun p=>o991 g a0 u23 u19 p
 have u26:=t fun p=>o1040 g u4 u23 u0 p
 have u27:=f fun p=>o444 g u25 u18 p
 have u28:=f fun p=>o422 g u8 u26 p
 o1104 g u22 u24 u28 u27
private lemma r109 (g:Ctx):F g 1 2 4→F g 3 9 11→T g 6 7 10→F g 9 11 14→F g 11 12 14→F g 11 13 14→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>r101 g p a1
 have u7:=f fun p=>r108 g p a0 a4 a3 a1 a2
 have u8:=t fun p=>r107 g p a0 a2 a5 a1
 have u9:=t fun p=>o693 g u0 u1 p a3
 have u10:=f fun p=>o418 g u5 u4 p
 have u11:=f fun p=>o371 g p u2 u8
 have u12:=t fun p=>o1089 g u9 u8 u10 p
 have u13:=t fun p=>o72 g p u11 u6
 have u14:=f fun p=>o337 g u13 p a2
 have u15:=t fun p=>o667 g u14 u0 u3 p
 have u16:=f fun p=>o886 g p u14 u0 u1
 have u17:=t fun p=>o659 g u16 u7 p a4
 have u18:=t fun p=>o662 g u16 u7 a3 p
 have u19:=t fun p=>o1040 g u2 u17 u0 p
 have u20:=f fun p=>o422 g u5 u19 p
 have u21:=t fun p=>r96 g u19 u7 a2 p u8 u16 a1
 have u22:=t fun p=>o1104 g u15 u18 u20 p
 o444 g u21 u12 u22
private lemma r110 (g:Ctx):F g 3 9 11→T g 6 7 10→F g 10 13 14→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r101 g p a0
 have u11:=f fun p=>o397 g p u2 a1
 have u12:=f fun p=>o133 g p u4 a0
 have u13:=t fun p=>o1038 g u4 u0 u1 p
 have u14:=f fun p=>o96 g u8 u6 p
 have u15:=f fun p=>o418 g u9 u7 p
 have u16:=f fun p=>o419 g u9 u7 p
 have u17:=t fun p=>o830 g u10 p u0 u1
 have u18:=t fun p=>o826 g u10 p u11 u6
 have u19:=f fun p=>o134 g p u4 u12
 have u20:=f fun p=>o95 g u14 u6 p
 have u21:=f fun p=>o1090 g u13 p u16 a2
 have u22:=f fun p=>o310 g p u17 a1
 have u23:=t fun p=>o73 g p u19 u10
 have u24:=f fun p=>o337 g u23 p a1
 have u25:=t fun p=>o664 g u24 u0 u1 p
 have u26:=t fun p=>o666 g u24 u0 u5 p
 have u27:=t fun p=>o667 g u24 u0 u5 p
 have u28:=t fun p=>o1095 g u25 u15 p u3
 have u29:=f fun p=>o1093 g u26 p u16 a2
 have u30:=f fun p=>r44 g p u26
 have u31:=t fun p=>r109 g p a0 a1 u21 u29 u30
 have u32:=f fun p=>o33 g u31 p u22
 have u33:=f fun p=>o268 g p u31 u18
 have u34:=f fun p=>o304 g u31 u18 p
 have u35:=t fun p=>o833 g u17 a1 u32 p
 have u36:=f fun p=>o734 g p u33 u22 u20
 have u37:=t fun p=>o163 g u35 a1 p
 have u38:=t fun p=>o530 g u36 a0 p u29
 have u39:=t fun p=>o533 g u36 a0 u21 p
 have u40:=f fun p=>o306 g u31 p u37
 have u41:=t fun p=>o1040 g u4 u38 u0 p
 have u42:=t fun p=>o829 g u10 u40 p u1
 have u43:=f fun p=>o422 g u9 u41 p
 have u44:=t fun p=>o989 g u42 u41 u34 p
 have u45:=t fun p=>o1104 g u27 u39 u43 p
 o444 g u44 u28 u45
private lemma r111 (g:Ctx):T g 9 11 12→F g 2 4 10→T g 8 11 14→T g 3 9 11→T g 6 9 15→T g 10 12 13→F g 10 13 14→T g 5 7 11→F g 5 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>o916 g a3 a0 p a8
 have u9:=t fun p=>o1040 g u2 a0 u0 p
 have u10:=f fun p=>o218 g u0 u4 p
 have u11:=f fun p=>o190 g u1 p u5
 have u12:=f fun p=>o390 g p u7 u6
 have u13:=f fun p=>o422 g u7 u9 p
 have u14:=t fun p=>o560 g u3 p u12 u11
 have u15:=t fun p=>o69 g u14 u8 p
 have u16:=f fun p=>o336 g u14 u8 p
 have u17:=f fun p=>o62 g u15 p a1
 have u18:=f fun p=>o1034 g a7 p u16 a6
 have u19:=t fun p=>o915 g a3 a0 u17 p
 have u20:=t fun p=>o1085 g a4 u10 u18 p
 have u21:=f fun p=>o411 g u19 a5 p
 o1104 g a2 u20 u13 u21
private lemma r112 (g:Ctx):T g 1 2 4→F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r92 g p a1 a2
 have u10:=f fun p=>r106 g p a1 a2
 have u11:=f fun p=>o218 g u0 u5 p
 have u12:=f fun p=>o190 g u2 p u6
 have u13:=f fun p=>o228 g u7 p u5
 have u14:=f fun p=>o390 g p u8 u7
 have u15:=f fun p=>o399 g p u8 u7
 have u16:=f fun p=>o418 g u8 u7 p
 have u17:=f fun p=>o419 g u8 u7 p
 have u18:=t fun p=>r110 g p u9 u10
 have u19:=f fun p=>o205 g a2 u13 p
 have u20:=f fun p=>o127 g u14 u12 p
 have u21:=t fun p=>o560 g u4 p u14 u12
 have u22:=t fun p=>o898 g u18 p u0 u5
 have u23:=f fun p=>o124 g u20 u6 p
 have u24:=f fun p=>o837 g u21 p a1 a2
 have u25:=f fun p=>o316 g p u22 u9
 have u26:=f fun p=>o337 g p u22 u9
 have u27:=f fun p=>o130 g u24 u19 p
 have u28:=f fun p=>o24 g u4 u25 p
 have u29:=t fun p=>o459 g p u4 u26 u23
 have u30:=t fun p=>o562 g u4 u26 u23 p
 have u31:=t fun p=>o564 g u4 u26 u23 p
 have u32:=t fun p=>o565 g u4 u26 u23 p
 have u33:=t fun p=>o595 g u28 p u0 u1
 have u34:=f fun p=>o268 g u29 a0 p
 have u35:=f fun p=>o269 g u29 a0 p
 have u36:=t fun p=>o1043 g u30 u0 u5 p
 have u37:=t fun p=>o1063 g u31 u0 u1 p
 have u38:=t fun p=>o1064 g u31 u0 u5 p
 have u39:=f fun p=>o53 g u21 p u34
 have u40:=t fun p=>o832 g u33 u9 u34 p
 have u41:=f fun p=>o1093 g u36 p u17 u10
 have u42:=t fun p=>o1095 g u37 u16 p u3
 have u43:=t fun p=>o892 g u18 u39 u15 p
 have u44:=t fun p=>o1068 g u31 u11 p u41
 have u45:=f fun p=>o404 g u40 p u42
 have u46:=f fun p=>o431 g u43 u44 p
 have u47:=f fun p=>r111 g p u35 u38 u18 u32 u42 u10 u43 u45
 have u48:=t fun p=>o1073 g u31 p u46 u3
 have u49:=t fun p=>o623 g p u47 u46 u3
 have u50:=t fun p=>o781 g u49 u4 u26 p
 have u51:=t fun p=>o784 g u49 u4 p u27
 have u52:=t fun p=>o790 g u49 p a1 a2
 have u53:=t fun p=>o911 g u50 u48 p u45
 have u54:=f fun p=>o271 g u29 u52 p
 o68 g u51 u53 u54
private lemma r113 (g:Ctx):F g 9 11 12→F g 5 10 12→F g 11 12 14→T g 3 9 11→F g 1 2 4→T g 3 4 5→T g 6 7 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o377 g a5 p u1
 have u7:=f fun p=>o389 g p u1 a6
 have u8:=f fun p=>o218 g u0 u3 p
 have u9:=t fun p=>o898 g a3 p u0 u3
 have u10:=f fun p=>o153 g u6 u4 p
 have u11:=f fun p=>o125 g u7 u4 p
 have u12:=f fun p=>o337 g p u9 a6
 have u13:=f fun p=>o152 g u10 u4 p
 have u14:=f fun p=>o124 g u11 u4 p
 have u15:=t fun p=>o564 g u2 u12 u14 p
 have u16:=f fun p=>o773 g p u2 u12 u14
 have u17:=t fun p=>o1068 g u15 u8 p a2
 have u18:=t fun p=>o615 g u16 p a0 a2
 have u19:=t fun p=>o984 g u18 p u0 u3
 have u20:=t fun p=>o164 g u19 a6 p
 have u21:=f fun p=>o380 g p u19 a6
 have u22:=t fun p=>o163 g u20 a6 p
 have u23:=t fun p=>o550 g u2 p u21 u13
 have u24:=f fun p=>o280 g p u23 a5
 have u25:=f fun p=>o327 g u23 a5 p
 have u26:=f fun p=>o331 g u23 p u22
 have u27:=f fun p=>o730 g p u24 u12 u14
 have u28:=f fun p=>o990 g p u17 u25 a1
 have u29:=t fun p=>o897 g a3 u26 p u3
 have u30:=t fun p=>o493 g u27 p a0 a2
 have u31:=f fun p=>o357 g p u29 u5
 o786 g u30 a4 u31 u28
private lemma r114 (g:Ctx):F g 5 10 12→F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r92 g p a1 a2
 have u11:=f fun p=>r106 g p a1 a2
 have u12:=f fun p=>r112 g p a1 a2
 have u13:=f fun p=>o215 g u0 u1 p
 have u14:=f fun p=>o190 g u2 p u7
 have u15:=t fun p=>o199 g u9 u8 p
 have u16:=f fun p=>o390 g p u9 u8
 have u17:=f fun p=>o399 g p u9 u8
 have u18:=f fun p=>o419 g u9 u8 p
 have u19:=t fun p=>r110 g p u10 u11
 have u20:=f fun p=>o214 g u13 u1 p
 have u21:=t fun p=>o198 g u15 u8 p
 have u22:=f fun p=>o127 g u16 u14 p
 have u23:=t fun p=>o560 g u5 p u16 u14
 have u24:=t fun p=>o578 g u12 p u17 u14
 have u25:=t fun p=>o898 g u19 p u0 u6
 have u26:=f fun p=>o124 g u22 u7 p
 have u27:=f fun p=>o349 g u24 p u21
 have u28:=f fun p=>o337 g p u25 u10
 have u29:=t fun p=>o893 g u19 p u27 a2
 have u30:=t fun p=>o562 g u5 u28 u26 p
 have u31:=t fun p=>o564 g u5 u28 u26 p
 have u32:=t fun p=>o1043 g u30 u0 u6 p
 have u33:=f fun p=>o1093 g u32 p u18 u11
 have u34:=t fun p=>r113 g p a0 u33 u19 u12 u29 u10
 have u35:=t fun p=>o916 g u19 u34 p a0
 have u36:=t fun p=>o1040 g u4 u34 u0 p
 have u37:=f fun p=>o336 g u23 u35 p
 have u38:=f fun p=>o422 g u9 u36 p
 have u39:=t fun p=>r94 g p a0 u37 u10
 have u40:=t fun p=>o1072 g u31 p u38 u3
 have u41:=f fun p=>o55 g u39 p u28
 have u42:=f fun p=>o327 g u39 u29 p
 have u43:=t fun p=>o581 g u12 u41 p u20
 o985 g u43 u40 u42 a0
private lemma r115 (g:Ctx):T g 9 11 12→F g 10 13 14→F g 1 2 4→F g 4 10 11→T g 3 4 5→T g 6 7 10→F g 12 13 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r110 g p a5 a1
 have u10:=f fun p=>o215 g u0 u1 p
 have u11:=f fun p=>o413 g u2 a5 p
 have u12:=f fun p=>o392 g p u4 a0
 have u13:=f fun p=>o405 g p u4 a0
 have u14:=t fun p=>o1038 g u4 u0 u1 p
 have u15:=t fun p=>o1040 g u4 a0 u0 p
 have u16:=f fun p=>o218 g u0 u6 p
 have u17:=f fun p=>o418 g u8 u7 p
 have u18:=f fun p=>o419 g u8 u7 p
 have u19:=t fun p=>o898 g u9 p u0 u6
 have u20:=f fun p=>o214 g u10 u1 p
 have u21:=f fun p=>o422 g u8 u15 p
 have u22:=f fun p=>o1090 g u14 p u18 a1
 have u23:=f fun p=>o337 g p u19 a5
 have u24:=t fun p=>o561 g u5 u23 p u20
 have u25:=t fun p=>o564 g u5 u23 u12 p
 have u26:=t fun p=>o565 g u5 u23 u12 p
 have u27:=f fun p=>o773 g p u5 u23 u12
 have u28:=t fun p=>o1063 g u25 u0 u1 p
 have u29:=t fun p=>o1064 g u25 u0 u6 p
 have u30:=t fun p=>o1072 g u25 p u21 u3
 have u31:=t fun p=>o1095 g u28 u17 p u3
 have u32:=f fun p=>o1104 g u29 p u21 a6
 have u33:=t fun p=>o618 g u27 p u22 u32
 have u34:=t fun p=>o1085 g u26 u16 p u32
 have u35:=t fun p=>o984 g u33 p u0 u6
 have u36:=t fun p=>o992 g u33 a0 p u11
 have u37:=f fun p=>o380 g p u35 a5
 have u38:=t fun p=>o550 g u5 p u37 u13
 have u39:=f fun p=>o280 g p u38 a4
 have u40:=f fun p=>o331 g u38 p u36
 have u41:=f fun p=>o730 g p u39 u23 u12
 have u42:=t fun p=>o897 g u9 u40 p u6
 have u43:=t fun p=>o496 g u41 p u22 u32
 have u44:=f fun p=>o357 g p u42 u7
 have u45:=t fun p=>o788 g u43 a2 p a3
 have u46:=t fun p=>o786 g u43 a2 u44 p
 have u47:=f fun p=>o363 g u45 p u31
 have u48:=t fun p=>o1010 g u46 u34 p a1
 have u49:=t fun p=>o905 g u24 u30 p u47
 o333 g u38 u49 u48
private lemma r116 (g:Ctx):F g 2 5 8→F g 5 8 11→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r92 g p a0 a1
 have u10:=f fun p=>r106 g p a0 a1
 have u11:=f fun p=>r112 g p a0 a1
 have u12:=t fun p=>r114 g p a0 a1
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=f fun p=>o190 g u2 p u6
 have u15:=f fun p=>o228 g u7 p u5
 have u16:=t fun p=>o199 g u8 u7 p
 have u17:=f fun p=>o390 g p u8 u7
 have u18:=f fun p=>o399 g p u8 u7
 have u19:=f fun p=>o418 g u8 u7 p
 have u20:=f fun p=>o419 g u8 u7 p
 have u21:=t fun p=>o216 g u0 p u9
 have u22:=t fun p=>r110 g p u9 u10
 have u23:=f fun p=>o205 g a1 u15 p
 have u24:=t fun p=>o198 g u16 u7 p
 have u25:=f fun p=>o127 g u17 u14 p
 have u26:=f fun p=>o157 g u18 u14 p
 have u27:=t fun p=>o578 g u11 p u18 u14
 have u28:=t fun p=>o207 g p u19 u12
 have u29:=t fun p=>o898 g u22 p u0 u5
 have u30:=f fun p=>o124 g u25 u6 p
 have u31:=f fun p=>o152 g u26 u6 p
 have u32:=f fun p=>o349 g u27 p u24
 have u33:=f fun p=>o844 g u27 p a0 a1
 have u34:=t fun p=>o208 g a1 p u28
 have u35:=f fun p=>o337 g p u29 u9
 have u36:=t fun p=>o893 g u22 p u32 a1
 have u37:=f fun p=>o161 g u33 a1 p
 have u38:=f fun p=>o162 g u33 u23 p
 have u39:=f fun p=>o1093 g u34 p u20 u10
 have u40:=t fun p=>o564 g u4 u35 u30 p
 have u41:=t fun p=>o565 g u4 u35 u30 p
 have u42:=f fun p=>o773 g p u4 u35 u30
 have u43:=t fun p=>o1063 g u40 u0 u1 p
 have u44:=t fun p=>o1064 g u40 u0 u5 p
 have u45:=t fun p=>o1068 g u40 u13 p u39
 have u46:=t fun p=>o1095 g u43 u19 p u3
 have u47:=f fun p=>o444 g u12 u46 p
 have u48:=f fun p=>r115 g p u10 u11 u38 u36 u9 u47
 have u49:=t fun p=>o615 g u42 p u48 u39
 have u50:=t fun p=>o984 g u49 p u0 u5
 have u51:=t fun p=>o164 g u50 u9 p
 have u52:=f fun p=>o380 g p u50 u9
 have u53:=t fun p=>o163 g u51 u9 p
 have u54:=t fun p=>o166 g u51 u21 p
 have u55:=t fun p=>o550 g u4 p u52 u31
 have u56:=f fun p=>o280 g p u55 u36
 have u57:=f fun p=>o331 g u55 p u53
 have u58:=f fun p=>o332 g u55 p u54
 have u59:=f fun p=>o730 g p u56 u35 u30
 have u60:=t fun p=>o897 g u22 u57 p u5
 have u61:=t fun p=>o493 g u59 p u48 u39
 have u62:=f fun p=>o357 g p u60 u7
 have u63:=t fun p=>o781 g u61 u4 u35 p
 have u64:=t fun p=>o787 g u61 u11 p u37
 have u65:=t fun p=>o788 g u61 u11 p u38
 have u66:=t fun p=>o786 g u61 u11 u62 p
 have u67:=f fun p=>o363 g u65 p u46
 have u68:=f fun p=>o408 g u66 u45 p
 have u69:=t fun p=>o545 g p u48 u68 u3
 have u70:=t fun p=>o1073 g u40 p u68 u3
 have u71:=t fun p=>o748 g u69 p u58 u37
 have u72:=t fun p=>o908 g u63 u70 u58 p
 have u73:=t fun p=>o909 g u63 u70 p u67
 have u74:=f fun p=>o360 g u64 u72 p
 have u75:=f fun p=>o293 g u71 u73 p
 have u76:=f fun p=>o1104 g u44 p u74 u47
 have u77:=f fun p=>o1010 g u66 p u75 u10
 o1085 g u41 u13 u77 u76
private lemma r117 (g:Ctx):T g 6 7 10→F g 9 11 12→F g 5 8 11→F g 1 2 4→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r116 g p a2
 have u9:=t fun p=>o216 g u0 p a0
 have u10:=t fun p=>o191 g u1 a0 p
 have u11:=f fun p=>o397 g p u1 a0
 have u12:=f fun p=>o413 g u1 a0 p
 have u13:=t fun p=>o898 g a4 p u0 u3
 have u14:=f fun p=>o190 g u1 p u4
 have u15:=f fun p=>o96 g u6 u4 p
 have u16:=f fun p=>o364 g p u7 u5
 have u17:=f fun p=>o419 g u7 u5 p
 have u18:=t fun p=>o192 g u10 u9 p
 have u19:=t fun p=>o577 g a3 p u11 u4
 have u20:=f fun p=>o337 g p u13 a0
 have u21:=f fun p=>o95 g u15 u4 p
 have u22:=t fun p=>o100 g u8 u18 p
 have u23:=f fun p=>o288 g p u8 u18
 have u24:=f fun p=>o349 g u19 p u18
 have u25:=f fun p=>o72 g u20 u21 p
 have u26:=t fun p=>o82 g u19 u22 p
 have u27:=f fun p=>o7 g p u19 u23
 have u28:=t fun p=>o517 g u23 u6 u4 p
 have u29:=t fun p=>o521 g u23 u16 u14 p
 have u30:=t fun p=>o893 g a4 p u24 a2
 have u31:=t fun p=>o1043 g u28 u0 u3 p
 have u32:=t fun p=>o1088 g u29 u12 p u2
 have u33:=f fun p=>o367 g u22 p u32
 have u34:=t fun p=>r113 g a1 u33 p a4 a3 u30 a0
 have u35:=t fun p=>o1093 g u31 u34 u17 p
 have u36:=f fun p=>o368 g u22 p u35
 have u37:=t fun p=>r94 g p u33 u36 a0
 have u38:=f fun p=>o55 g u37 p u20
 have u39:=f fun p=>o60 g u37 p u25
 have u40:=f fun p=>o327 g u37 u30 p
 have u41:=t fun p=>o88 g u38 p u26
 have u42:=t fun p=>o516 g u27 u39 p a1
 have u43:=t fun p=>o163 g u41 a0 p
 have u44:=f fun p=>o1007 g u42 p u40 u36
 have u45:=f fun p=>o331 g u37 p u43
 have u46:=t fun p=>r104 g u19 p u44 u20 u36 u37 a4 a2
 have u47:=t fun p=>o897 g a4 u45 p u3
 o357 g u46 u47 u5
private lemma r118 (g:Ctx):T g 11 12 14→T g 2 3 4→F g 1 2 5→F g 0 2 5→F g 1 2 4→F g 4 5 10→F g 6 7 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=t fun p=>o1117 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=f fun p=>o218 g u0 u3 p
 have u10:=f fun p=>o190 g u1 p u4
 have u11:=t fun p=>o517 g a3 u6 u4 p
 have u12:=t fun p=>o519 g a3 u6 u4 p
 have u13:=f fun p=>o731 g p a3 u6 u4
 have u14:=f fun p=>o738 g p a3 u6 u4
 have u15:=f fun p=>o740 g p a3 u6 u4
 have u16:=t fun p=>o199 g u7 u5 p
 have u17:=f fun p=>o364 g p u7 u5
 have u18:=f fun p=>o399 g p u7 u5
 have u19:=f fun p=>o419 g u7 u5 p
 have u20:=t fun p=>o1043 g u11 u0 u3 p
 have u21:=f fun p=>o157 g u18 u10 p
 have u22:=t fun p=>o1093 g u20 a0 u19 p
 have u23:=f fun p=>r44 g p u20
 have u24:=f fun p=>o152 g u21 u4 p
 have u25:=f fun p=>o428 g u16 p u22
 have u26:=f fun p=>o445 g p u22 u8
 have u27:=t fun p=>o1069 g u12 u9 p u23
 have u28:=f fun p=>o1046 g u2 p a6 u25
 have u29:=f fun p=>o1005 g p u27 a5 u26
 have u30:=t fun p=>o495 g u13 p u28 u23
 have u31:=t fun p=>o532 g u14 p u28 u23
 have u32:=t fun p=>o536 g u15 p u28 u23
 have u33:=t fun p=>o786 g u30 a4 p u29
 have u34:=t fun p=>o984 g u32 p u0 u3
 have u35:=t fun p=>o58 g a1 u33 p
 have u36:=f fun p=>o357 g u33 p u5
 have u37:=f fun p=>o328 g a1 p u34
 have u38:=f fun p=>o345 g u35 p u5
 have u39:=t fun p=>o897 g u31 p u36 u3
 have u40:=t fun p=>o797 g u30 p u38 u3
 have u41:=f fun p=>o763 g p u39 a2 u17
 have u42:=f fun p=>o714 g p u40 a3 u17
 o477 g u42 u41 u37 u24
private lemma r119 (g:Ctx):T g 2 3 4→F g 9 11 12→F g 5 10 12→T g 3 9 11→F g 1 2 4→F g 1 2 5→F g 0 2 5→F g 6 7 10→T g 3 4 5→False:=
 fun a0 a1 a2 _a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>o327 g a0 a8 p
 have u8:=f fun p=>o218 g u0 u2 p
 have u9:=t fun p=>o519 g a6 u5 u3 p
 have u10:=f fun p=>o731 g p a6 u5 u3
 have u11:=f fun p=>o740 g p a6 u5 u3
 have u12:=f fun p=>o364 g p u6 u4
 have u13:=f fun p=>r118 g p a0 a5 a6 a4 u7 a7
 have u14:=t fun p=>o493 g u10 p a1 u13
 have u15:=t fun p=>o535 g u11 p a1 u13
 have u16:=t fun p=>o1068 g u9 u8 p u13
 have u17:=t fun p=>o789 g u14 a5 u12 p
 have u18:=t fun p=>o984 g u15 p u0 u2
 have u19:=f fun p=>o990 g p u16 u7 a2
 have u20:=f fun p=>o431 g u17 u16 p
 have u21:=f fun p=>o767 g p u18 a5 u12
 have u22:=t fun p=>o786 g u14 a4 p u19
 have u23:=t fun p=>o545 g p a1 u20 u1
 have u24:=t fun p=>o1073 g u9 p u20 u1
 have u25:=f fun p=>o357 g u22 p u4
 have u26:=f fun p=>o986 g p u24 u7 a2
 have u27:=t fun p=>o800 g u14 p u25 u2
 have u28:=t fun p=>o744 g u23 p u21 u26
 o716 g u28 u27 a6 u12
private lemma r120 (g:Ctx):F g 11 12 14→F g 4 6 11→F g 9 11 12→F g 1 2 5→F g 0 2 5→F g 4 7 8→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=f fun p=>o218 g u0 u2 p
 have u8:=t fun p=>o519 g a4 u5 u3 p
 have u9:=f fun p=>o731 g p a4 u5 u3
 have u10:=f fun p=>o740 g p a4 u5 u3
 have u11:=f fun p=>o364 g p u6 u4
 have u12:=t fun p=>o1068 g u8 u7 p a0
 have u13:=t fun p=>o493 g u9 p a2 a0
 have u14:=t fun p=>o535 g u10 p a2 a0
 have u15:=t fun p=>o789 g u13 a3 u11 p
 have u16:=t fun p=>o800 g u13 p a5 u2
 have u17:=t fun p=>o984 g u14 p u0 u2
 have u18:=f fun p=>o431 g u15 u12 p
 have u19:=f fun p=>o716 g p u16 a4 u11
 have u20:=f fun p=>o767 g p u17 a3 u11
 have u21:=t fun p=>o545 g p a2 u18 u1
 o744 g u21 u19 u20 a1
private lemma r121 (g:Ctx):F g 9 11 12→F g 1 2 4→T g 3 9 11→F g 5 8 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r116 g p a3
 have u12:=f fun p=>r117 g p a0 a3 a1 a2
 have u13:=f fun p=>o190 g u2 p u7
 have u14:=t fun p=>o199 g u10 u8 p
 have u15:=f fun p=>o364 g p u10 u8
 have u16:=f fun p=>o390 g p u10 u8
 have u17:=f fun p=>o399 g p u10 u8
 have u18:=f fun p=>o418 g u10 u8 p
 have u19:=f fun p=>o419 g u10 u8 p
 have u20:=t fun p=>o97 g u11 u10 p
 have u21:=t fun p=>o198 g u14 u8 p
 have u22:=t fun p=>o560 g u5 p u16 u13
 have u23:=f fun p=>o157 g u17 u13 p
 have u24:=t fun p=>o578 g a1 p u17 u13
 have u25:=t fun p=>o106 g u20 u8 p
 have u26:=t fun p=>o100 g u11 u21 p
 have u27:=f fun p=>o288 g p u11 u21
 have u28:=f fun p=>o309 g p u11 u21
 have u29:=f fun p=>o335 g u22 p u21
 have u30:=f fun p=>o152 g u23 u7 p
 have u31:=f fun p=>o156 g u23 u13 p
 have u32:=f fun p=>o349 g u24 p u21
 have u33:=f fun p=>o4 g p u22 u27
 have u34:=t fun p=>o517 g u27 u9 u7 p
 have u35:=t fun p=>o519 g u27 u9 u7 p
 have u36:=f fun p=>o731 g p u27 u9 u7
 have u37:=f fun p=>o740 g p u27 u9 u7
 have u38:=t fun p=>o893 g a2 p u32 a3
 have u39:=t fun p=>o1043 g u34 u0 u6 p
 have u40:=t fun p=>o1063 g u35 u0 u1 p
 have u41:=f fun p=>r44 g p u39
 have u42:=t fun p=>o1095 g u40 u18 p u3
 have u43:=f fun p=>o367 g u26 p u42
 have u44:=f fun p=>r119 g p a0 u43 a2 a1 u28 u27 u12 u38
 have u45:=t fun p=>o500 g u33 u44 p u30
 have u46:=t fun p=>o501 g u33 u44 p u31
 have u47:=f fun p=>o887 g u45 p u29 a3
 have u48:=f fun p=>o386 g u46 p u8
 have u49:=t fun p=>r120 g p u47 a0 u28 u27 u48
 have u50:=t fun p=>o259 g p u41 u49
 have u51:=t fun p=>o1093 g u39 u49 u19 p
 have u52:=f fun p=>o376 g u25 p u51
 have u53:=f fun p=>o1046 g u4 p u12 u52
 have u54:=f fun p=>o1049 g u34 p u12 u52
 have u55:=f fun p=>o1051 g p u50 u12 u52
 have u56:=t fun p=>o536 g u37 p u53 u41
 have u57:=t fun p=>o497 g u36 p u54 u3
 have u58:=t fun p=>o984 g u56 p u0 u6
 have u59:=t fun p=>o817 g u57 p u47 u55
 o767 g u59 u58 u28 u15
private lemma r122 (g:Ctx):F g 1 2 4→T g 3 9 11→F g 5 8 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r116 g p a2
 have u12:=t fun p=>r121 g p a0 a1 a2
 have u13:=t fun p=>o898 g a1 p u0 u6
 have u14:=f fun p=>o190 g u2 p u7
 have u15:=t fun p=>o199 g u10 u8 p
 have u16:=f fun p=>o390 g p u10 u8
 have u17:=f fun p=>o399 g p u10 u8
 have u18:=f fun p=>o418 g u10 u8 p
 have u19:=t fun p=>o97 g u11 u10 p
 have u20:=t fun p=>o1040 g u4 u12 u0 p
 have u21:=t fun p=>o198 g u15 u8 p
 have u22:=t fun p=>o560 g u5 p u16 u14
 have u23:=t fun p=>o578 g a0 p u17 u14
 have u24:=t fun p=>o106 g u19 u8 p
 have u25:=f fun p=>o373 g u19 u20 p
 have u26:=t fun p=>o100 g u11 u21 p
 have u27:=f fun p=>o288 g p u11 u21
 have u28:=t fun p=>o81 g u23 u11 p
 have u29:=f fun p=>o349 g u23 p u21
 have u30:=t fun p=>o519 g u27 u9 u7 p
 have u31:=t fun p=>o893 g a1 p u29 a2
 have u32:=t fun p=>o1063 g u30 u0 u1 p
 have u33:=t fun p=>o1072 g u30 p u25 u3
 have u34:=t fun p=>o1095 g u32 u18 p u3
 have u35:=f fun p=>o367 g u26 p u34
 have u36:=f fun p=>o375 g u24 p u34
 have u37:=t fun p=>o916 g a1 u12 p u35
 have u38:=t fun p=>o1041 g u4 u12 p u36
 have u39:=f fun p=>o336 g u22 u37 p
 have u40:=f fun p=>o337 g p u13 u38
 have u41:=t fun p=>r94 g p u35 u39 u38
 have u42:=f fun p=>o55 g u41 p u40
 have u43:=f fun p=>o327 g u41 u31 p
 have u44:=t fun p=>o85 g u42 p u28
 o985 g u44 u33 u43 u35
private lemma r123 (g:Ctx):T g 9 11 12→T g 3 9 11→T g 8 11 14→T g 10 12 13→T g 6 9 15→F g 2 4 10→T g 5 7 11→F g 5 10 12→F g 3 4 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>r38 g p
 have u1:=t fun p=>r111 g a0 a5 a2 a1 a4 a3 p a6 a7
 have u2:=t fun p=>o915 g a1 a0 a8 p
 have u3:=f fun p=>o412 g p u1 u0
 o187 g u2 a3 u3
private lemma r124 (g:Ctx):F g 11 12 14→T g 5 7 11→T g 2 5 8→F g 3 4 10→F g 2 3 6→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>o822 g a2 a4 p u0
 have u12:=f fun p=>o261 g a0 u3 p
 have u13:=f fun p=>o25 g u4 a4 p
 have u14:=f fun p=>o218 g u0 u5 p
 have u15:=t fun p=>o695 g u0 u5 p a0
 have u16:=f fun p=>o190 g u2 p u6
 have u17:=t fun p=>o94 g u8 p a2
 have u18:=f fun p=>o96 g u8 u6 p
 have u19:=t fun p=>o199 g u9 u7 p
 have u20:=f fun p=>o390 g p u9 u7
 have u21:=f fun p=>o418 g u9 u7 p
 have u22:=f fun p=>o365 g a2 p u15
 have u23:=f fun p=>o95 g u18 u6 p
 have u24:=t fun p=>o198 g u19 u7 p
 have u25:=t fun p=>o560 g u4 p u20 u16
 have u26:=f fun p=>o41 g u13 u23 p
 have u27:=f fun p=>o72 g a4 u23 p
 have u28:=t fun p=>o100 g a2 u24 p
 have u29:=f fun p=>o288 g p a2 u24
 have u30:=f fun p=>o309 g p a2 u24
 have u31:=f fun p=>o335 g u25 p u24
 have u32:=t fun p=>o597 g u26 p a5 a0
 have u33:=t fun p=>o568 g u4 u27 p a5
 have u34:=f fun p=>o4 g p u25 u29
 have u35:=t fun p=>o519 g u29 u8 u6 p
 have u36:=t fun p=>o520 g u29 u8 u6 p
 have u37:=f fun p=>o731 g p u29 u8 u6
 have u38:=t fun p=>r121 g a5 p u33 u22
 have u39:=t fun p=>o1063 g u35 u0 u1 p
 have u40:=t fun p=>o1064 g u35 u0 u5 p
 have u41:=t fun p=>o1068 g u35 u14 p a0
 have u42:=t fun p=>o493 g u37 p a5 a0
 have u43:=f fun p=>o32 g u38 p u30
 have u44:=t fun p=>o1095 g u39 u21 p u3
 have u45:=f fun p=>o431 g a1 u41 p
 have u46:=t fun p=>o781 g u42 u4 a4 p
 have u47:=f fun p=>o367 g u28 p u44
 have u48:=f fun p=>o247 g a5 u45 p
 have u49:=t fun p=>o545 g p a5 u45 u3
 have u50:=t fun p=>o1073 g u35 p u45 u3
 have u51:=t fun p=>r65 g u43 u34 u12 u48 a0 p u32 u22 u11
 have u52:=t fun p=>o749 g u49 p u31 u22
 have u53:=t fun p=>o909 g u46 u50 a3 p
 have u54:=t fun p=>o911 g u46 u50 p u47
 have u55:=f fun p=>o369 g u17 u51 p
 have u56:=t fun p=>o187 g u53 u44 p
 have u57:=f fun p=>o411 g u53 u44 p
 have u58:=f fun p=>o294 g u52 u54 p
 have u59:=f fun p=>o412 g u56 p u10
 have u60:=f fun p=>o1104 g u40 p u55 u57
 have u61:=f fun p=>o1034 g a1 p u58 u59
 o1085 g u36 u14 u61 u60
private lemma r125 (g:Ctx):T g 3 9 11→F g 5 8 11→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r116 g p a1
 have u12:=t fun p=>r122 g p a0 a1
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=t fun p=>o898 g a0 p u0 u5
 have u15:=f fun p=>o190 g u2 p u6
 have u16:=t fun p=>o199 g u9 u7 p
 have u17:=f fun p=>o390 g p u9 u7
 have u18:=f fun p=>o399 g p u9 u7
 have u19:=f fun p=>o418 g u9 u7 p
 have u20:=f fun p=>o419 g u9 u7 p
 have u21:=t fun p=>o94 g u8 p u11
 have u22:=t fun p=>o97 g u11 u9 p
 have u23:=t fun p=>o198 g u16 u7 p
 have u24:=t fun p=>o560 g u4 p u17 u15
 have u25:=f fun p=>o151 g p u2 u18
 have u26:=t fun p=>o102 g p u0 u21
 have u27:=f fun p=>o312 g p u22 u7
 have u28:=t fun p=>o100 g u11 u23 p
 have u29:=f fun p=>o288 g p u11 u23
 have u30:=f fun p=>o309 g p u11 u23
 have u31:=t fun p=>o67 g u24 u28 p
 have u32:=f fun p=>o4 g p u24 u29
 have u33:=t fun p=>o517 g u29 u8 u6 p
 have u34:=t fun p=>o518 g u29 u8 u6 p
 have u35:=t fun p=>o519 g u29 u8 u6 p
 have u36:=t fun p=>o520 g u29 u8 u6 p
 have u37:=f fun p=>o731 g p u29 u8 u6
 have u38:=f fun p=>o32 g u12 p u30
 have u39:=t fun p=>o470 g p u30 u8 u6
 have u40:=t fun p=>o1043 g u33 u0 u5 p
 have u41:=f fun p=>o448 g u34 p u10
 have u42:=t fun p=>o1063 g u35 u0 u1 p
 have u43:=t fun p=>o1064 g u35 u0 u5 p
 have u44:=f fun p=>o53 g u24 p u38
 have u45:=f fun p=>o821 g p u14 u38 u18
 have u46:=f fun p=>o826 g p u38 u25 u6
 have u47:=f fun p=>o269 g u39 u12 p
 have u48:=f fun p=>r44 g p u40
 have u49:=t fun p=>o1095 g u42 u19 p u3
 have u50:=t fun p=>o892 g a0 u44 u18 p
 have u51:=t fun p=>o511 g u32 u46 p u41
 have u52:=f fun p=>o62 g u31 p u47
 have u53:=t fun p=>o1069 g u35 u13 p u48
 have u54:=f fun p=>o367 g u28 p u49
 have u55:=t fun p=>o935 g u51 u44 u18 p
 have u56:=f fun p=>r123 g p a0 u43 u49 u36 u47 u50 u54 u52
 have u57:=f fun p=>o434 g u55 p u10
 have u58:=t fun p=>r124 g p u50 u11 u52 u45 u56
 have u59:=f fun p=>o432 g u50 p u58
 have u60:=f fun p=>o454 g u40 u58 p
 have u61:=t fun p=>o1093 g u40 u58 u20 p
 have u62:=f fun p=>o412 g p u61 u10
 have u63:=f fun p=>o875 g u26 p u47 u62
 have u64:=f fun p=>o879 g p u53 u47 u62
 have u65:=f fun p=>o1059 g u33 p u63 u57
 have u66:=f fun p=>o813 g p u27 u64 u59
 o498 g u37 u66 u65 u60
private lemma r126 (g:Ctx):F g 9 11 12→F g 1 3 9→F g 0 2 5→F g 3 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>o142 g a3 a0 p
 have u10:=t fun p=>o484 g p a1 a3 a0
 have u11:=t fun p=>o607 g a1 a3 a0 p
 have u12:=t fun p=>r101 g p a3
 have u13:=f fun p=>o133 g p u3 a3
 have u14:=t fun p=>o517 g a2 u7 u5 p
 have u15:=t fun p=>o199 g u8 u6 p
 have u16:=f fun p=>o419 g u8 u6 p
 have u17:=t fun p=>o611 g a1 u9 p u2
 have u18:=f fun p=>o709 g u10 p a2 u7
 have u19:=f fun p=>o134 g p u3 u13
 have u20:=t fun p=>o1043 g u14 u0 u4 p
 have u21:=t fun p=>o604 g u18 p u0 u1
 have u22:=t fun p=>o73 g p u19 u12
 have u23:=t fun p=>o1093 g u20 u11 u16 p
 have u24:=f fun p=>o337 g u22 u21 p
 have u25:=f fun p=>o428 g u15 p u23
 o1049 g u14 u17 u24 u25
private lemma r127 (g:Ctx):F g 5 8 11→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r116 g p a0
 have u11:=f fun p=>r125 g p a0
 have u12:=t fun p=>o1038 g u4 u0 u1 p
 have u13:=f fun p=>o190 g u2 p u6
 have u14:=t fun p=>o199 g u9 u7 p
 have u15:=f fun p=>o399 g p u9 u7
 have u16:=f fun p=>o418 g u9 u7 p
 have u17:=t fun p=>o97 g u10 u9 p
 have u18:=t fun p=>r101 g p u11
 have u19:=t fun p=>o198 g u14 u7 p
 have u20:=t fun p=>o106 g u17 u7 p
 have u21:=t fun p=>o827 g u18 p u15 u13
 have u22:=f fun p=>o288 g p u10 u19
 have u23:=f fun p=>o309 g p u10 u19
 have u24:=t fun p=>o517 g u22 u8 u6 p
 have u25:=t fun p=>o519 g u22 u8 u6 p
 have u26:=f fun p=>o32 g p u21 u23
 have u27:=f fun p=>o771 g p u23 u8 u6
 have u28:=t fun p=>o1043 g u24 u0 u5 p
 have u29:=t fun p=>o1063 g u25 u0 u1 p
 have u30:=t fun p=>r126 g p u27 u22 u11
 have u31:=f fun p=>r44 g p u28
 have u32:=t fun p=>o1095 g u29 u16 p u3
 have u33:=f fun p=>o447 g u4 u30 p
 have u34:=t fun p=>o1040 g u4 u30 u0 p
 have u35:=f fun p=>o375 g u20 p u32
 have u36:=f fun p=>o373 g u17 u34 p
 have u37:=t fun p=>o1041 g u4 u30 p u35
 have u38:=f fun p=>o1091 g u12 p u36 u3
 r109 g u26 u11 u37 u38 u33 u31
private lemma r128 (g:Ctx):T g 6 7 10→T g 6 8 12→F g 9 11 14→F g 3 9 11→F g 11 12 14→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>r38 g p
 have u6:=t fun p=>r101 g p a3
 have u7:=t fun p=>r110 g a3 a0 p
 have u8:=f fun p=>o215 g u0 u1 p
 have u9:=f fun p=>o397 g p u2 a0
 have u10:=f fun p=>o261 g a4 u3 p
 have u11:=t fun p=>o830 g u6 p u0 u1
 have u12:=t fun p=>o257 g p u3 u7
 have u13:=f fun p=>o445 g p u7 u5
 have u14:=f fun p=>o214 g u8 u1 p
 have u15:=t fun p=>o826 g u6 p u9 u4
 have u16:=t fun p=>r109 g p a3 a0 a2 a4 u10
 have u17:=f fun p=>o310 g p u11 a0
 have u18:=t fun p=>o258 g p u3 u12
 have u19:=f fun p=>o304 g u16 u15 p
 have u20:=f fun p=>o33 g u16 p u17
 have u21:=f fun p=>o213 g p u18 u13
 have u22:=t fun p=>o828 g u6 u20 p u14
 o985 g u22 a1 u19 u21
private lemma r129 (g:Ctx):F g 3 9 11→T g 9 11 12→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r127 g p
 have u11:=t fun p=>r101 g p a0
 have u12:=f fun p=>o215 g u0 u1 p
 have u13:=t fun p=>o221 g u4 a1 p
 have u14:=f fun p=>o370 g p u4 a1
 have u15:=f fun p=>o405 g p u4 a1
 have u16:=f fun p=>o447 g u4 a1 p
 have u17:=t fun p=>o1038 g u4 u0 u1 p
 have u18:=t fun p=>o1040 g u4 a1 u0 p
 have u19:=f fun p=>o190 g u2 p u7
 have u20:=t fun p=>o199 g u9 u8 p
 have u21:=f fun p=>o399 g p u9 u8
 have u22:=f fun p=>o418 g u9 u8 p
 have u23:=f fun p=>o214 g u12 u1 p
 have u24:=t fun p=>o1043 g u13 u0 u6 p
 have u25:=t fun p=>o72 g p u14 u11
 have u26:=f fun p=>o261 g u16 u3 p
 have u27:=f fun p=>o435 g p u17 a1
 have u28:=f fun p=>o422 g u9 u18 p
 have u29:=t fun p=>o827 g u11 p u21 u19
 have u30:=t fun p=>o1042 g u4 a1 p u22
 have u31:=f fun p=>o365 g p u10 u24
 have u32:=t fun p=>o697 g u0 u6 p u26
 have u33:=f fun p=>o1091 g u17 p u28 u3
 have u34:=f fun p=>o340 g u25 p u30
 have u35:=f fun p=>o439 g u10 u32 p
 have u36:=t fun p=>o670 g u34 p u28 u3
 have u37:=f fun p=>r128 g p u36 u33 a0 u16
 have u38:=t fun p=>o1041 g u4 a1 u37 p
 have u39:=f fun p=>o426 g u20 u38 p
 have u40:=f fun p=>o1089 g u17 p u22 u39
 have u41:=f fun p=>o1095 g p u22 u39 u3
 have u42:=t fun p=>o532 g p a0 u40 u26
 have u43:=f fun p=>o979 g p a0 u40 u35
 have u44:=t fun p=>o681 g p u0 u1 u41
 have u45:=f fun p=>o883 g p u31 u27 u41
 have u46:=f fun p=>o1063 g p u0 u1 u41
 have u47:=t fun p=>o467 g p u5 u45 u43
 have u48:=f fun p=>o268 g u47 p u29
 have u49:=t fun p=>o583 g u48 p u15 u46
 have u50:=f fun p=>o353 g u49 p u30
 have u51:=t fun p=>o650 g p u50 u23 u41
 have u52:=f fun p=>o291 g p u51 u44
 have u53:=f fun p=>o328 g p u51 u44
 have u54:=t fun p=>o9 g u52 p u42
 have u55:=t fun p=>r91 g u38 u53 p u32
 o299 g u54 u55 a1
private lemma r130 (g:Ctx):T g 7 10 12→F g 1 2 4→T g 6 8 10→T g 8 11 13→F g 4 5 8→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=f fun p=>o215 g u0 u1 p
 have u10:=f fun p=>o218 g u0 u5 p
 have u11:=f fun p=>o190 g u2 p u6
 have u12:=f fun p=>o155 g p u8 a4
 have u13:=t fun p=>o199 g u8 u7 p
 have u14:=f fun p=>o390 g p u8 u7
 have u15:=f fun p=>o418 g u8 u7 p
 have u16:=f fun p=>o214 g u9 u1 p
 have u17:=f fun p=>o217 g u10 u5 p
 have u18:=f fun p=>o197 g u8 p u11
 have u19:=f fun p=>o157 g u12 u11 p
 have u20:=f fun p=>o426 g u13 a0 p
 have u21:=f fun p=>o127 g u14 u11 p
 have u22:=f fun p=>o152 g u19 u6 p
 have u23:=f fun p=>o1095 g p u15 u20 u3
 have u24:=f fun p=>o124 g u21 u6 p
 have u25:=t fun p=>o664 g p u0 u1 u23
 have u26:=t fun p=>o681 g p u0 u1 u23
 have u27:=f fun p=>o1012 g p a4 u18 u23
 have u28:=f fun p=>o1063 g p u0 u1 u23
 have u29:=t fun p=>o564 g u4 p u24 u28
 have u30:=t fun p=>o583 g a1 p u22 u28
 have u31:=f fun p=>o340 g u29 p a2
 have u32:=f fun p=>o353 g u30 p a2
 have u33:=t fun p=>o605 g p u31 u16 u23
 have u34:=t fun p=>o650 g p u32 u16 u23
 have u35:=f fun p=>o277 g p u33 u25
 have u36:=f fun p=>o314 g p u34 u26
 have u37:=f fun p=>o328 g p u34 u26
 have u38:=t fun p=>o479 g u35 u36 p u27
 have u39:=t fun p=>r91 g a0 u37 p a3
 o889 g u38 u39 u31 u17
private lemma r131 (g:Ctx):F g 1 2 4→T g 9 11 12→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r127 g p
 have u12:=t fun p=>r129 g p a1
 have u13:=f fun p=>o215 g u0 u1 p
 have u14:=t fun p=>o221 g u4 a1 p
 have u15:=f fun p=>o392 g p u4 a1
 have u16:=f fun p=>o405 g p u4 a1
 have u17:=f fun p=>o446 g u4 a1 p
 have u18:=f fun p=>o447 g u4 a1 p
 have u19:=t fun p=>o1038 g u4 u0 u1 p
 have u20:=t fun p=>o1040 g u4 a1 u0 p
 have u21:=f fun p=>o190 g u2 p u7
 have u22:=f fun p=>o227 g u8 p u6
 have u23:=f fun p=>o399 g p u9 u8
 have u24:=f fun p=>o418 g u9 u8 p
 have u25:=t fun p=>o898 g u12 p u0 u6
 have u26:=f fun p=>o214 g u13 u1 p
 have u27:=t fun p=>o1043 g u14 u0 u6 p
 have u28:=f fun p=>o261 g u18 u3 p
 have u29:=f fun p=>o422 g u9 u20 p
 have u30:=t fun p=>o705 g u22 p u17 u3
 have u31:=t fun p=>o578 g a0 p u23 u21
 have u32:=t fun p=>o1042 g u4 a1 p u24
 have u33:=f fun p=>o400 g p u11 u27
 have u34:=t fun p=>o697 g u0 u6 p u28
 have u35:=f fun p=>o1091 g u19 p u29 u3
 have u36:=f fun p=>r130 g p a0 u32 u34 u33
 have u37:=t fun p=>o1041 g u4 a1 p u36
 have u38:=f fun p=>o337 g p u25 u37
 have u39:=t fun p=>o561 g u5 u38 p u26
 have u40:=t fun p=>o564 g u5 u38 u15 p
 have u41:=f fun p=>o773 g p u5 u38 u15
 have u42:=t fun p=>o1063 g u40 u0 u1 p
 have u43:=t fun p=>o1064 g u40 u0 u6 p
 have u44:=t fun p=>o1072 g u40 p u29 u3
 have u45:=t fun p=>o1095 g u42 u24 p u3
 have u46:=f fun p=>o440 g u11 u43 p
 have u47:=t fun p=>o1037 g u11 u43 p u3
 have u48:=t fun p=>o618 g u41 p u35 u46
 have u49:=f fun p=>o350 g u31 p u47
 have u50:=t fun p=>o984 g u48 p u0 u6
 have u51:=t fun p=>o904 g u39 u44 p u49
 have u52:=f fun p=>o351 g p u50 u37
 have u53:=f fun p=>o380 g p u50 u37
 have u54:=t fun p=>o581 g a0 u52 p u26
 have u55:=t fun p=>o550 g u5 p u53 u16
 have u56:=f fun p=>o280 g p u55 u51
 have u57:=f fun p=>o327 g u55 u51 p
 have u58:=f fun p=>o730 g p u56 u38 u15
 have u59:=t fun p=>o985 g u54 u44 u57 p
 have u60:=t fun p=>o496 g u58 p u35 u46
 have u61:=t fun p=>o212 g u59 u47 p
 have u62:=f fun p=>o444 g u59 u45 p
 have u63:=t fun p=>o801 g u60 p u0 u6
 have u64:=f fun p=>o445 g u61 p u10
 have u65:=t fun p=>o777 g u63 u37 a0 p
 have u66:=t fun p=>r115 g a1 u64 a0 p u51 u37 u62
 o362 g u65 u66 u30
private lemma r132 (g:Ctx):T g 10 12 13→T g 9 11 12→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r127 g p
 have u11:=t fun p=>r129 g p a1
 have u12:=t fun p=>r131 g p a1
 have u13:=f fun p=>o215 g u0 u1 p
 have u14:=f fun p=>o392 g p u4 a1
 have u15:=t fun p=>o1040 g u4 a1 u0 p
 have u16:=f fun p=>o190 g u2 p u7
 have u17:=t fun p=>o199 g u9 u8 p
 have u18:=f fun p=>o390 g p u9 u8
 have u19:=t fun p=>o200 g u9 u10 p
 have u20:=t fun p=>o898 g u11 p u0 u6
 have u21:=f fun p=>o214 g u13 u1 p
 have u22:=f fun p=>o422 g u9 u15 p
 have u23:=f fun p=>o426 g u17 p a0
 have u24:=t fun p=>o560 g u5 p u18 u16
 have u25:=t fun p=>o1041 g u4 a1 p u23
 have u26:=f fun p=>o316 g p u20 u25
 have u27:=f fun p=>o337 g p u20 u25
 have u28:=f fun p=>o24 g u5 u26 p
 have u29:=t fun p=>o459 g p u5 u27 u14
 have u30:=t fun p=>o561 g u5 u27 p u21
 have u31:=t fun p=>o564 g u5 u27 u14 p
 have u32:=t fun p=>o565 g u5 u27 u14 p
 have u33:=t fun p=>o595 g u28 p u0 u1
 have u34:=f fun p=>o268 g u29 u12 p
 have u35:=f fun p=>o269 g u29 u12 p
 have u36:=t fun p=>o1064 g u31 u0 u6 p
 have u37:=t fun p=>o1072 g u31 p u22 u3
 have u38:=t fun p=>o832 g u33 u25 u34 p
 have u39:=f fun p=>o404 g u38 p a0
 have u40:=t fun p=>o906 g u30 u37 p u39
 have u41:=t fun p=>r123 g a1 u11 u36 a0 u32 u35 u19 u39 p
 have u42:=t fun p=>o69 g u24 u40 p
 o62 g u42 u41 u35
private lemma r133 (g:Ctx):T g 9 11 12→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r127 g p
 have u9:=t fun p=>r129 g p a0
 have u10:=t fun p=>r131 g p a0
 have u11:=f fun p=>r132 g p a0
 have u12:=t fun p=>o221 g u3 a0 p
 have u13:=t fun p=>o1038 g u3 u0 u1 p
 have u14:=f fun p=>o418 g u7 u6 p
 have u15:=f fun p=>o347 g p u9 a0
 have u16:=t fun p=>o1043 g u12 u0 u5 p
 have u17:=f fun p=>o435 g p u13 a0
 have u18:=f fun p=>o1095 g p u14 u11 u2
 have u19:=f fun p=>o391 g p u8 u16
 have u20:=f fun p=>o400 g p u8 u16
 have u21:=f fun p=>o955 g p u19 u17 u18
 have u22:=t fun p=>o632 g p u20 u17 u18
 have u23:=t fun p=>o463 g p u4 u15 u21
 o268 g u23 u10 u22
private lemma r134 (g:Ctx):F g 10 12 13→T g 1 2 4→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r127 g p
 have u11:=f fun p=>r133 g p
 have u12:=f fun p=>o218 g u0 u5 p
 have u13:=f fun p=>o190 g u2 p u6
 have u14:=f fun p=>o228 g u7 p u5
 have u15:=f fun p=>o96 g u8 u6 p
 have u16:=f fun p=>o390 g p u9 u7
 have u17:=f fun p=>o399 g p u9 u7
 have u18:=f fun p=>o418 g u9 u7 p
 have u19:=f fun p=>o419 g u9 u7 p
 have u20:=t fun p=>o200 g u9 u10 p
 have u21:=f fun p=>o217 g u12 u5 p
 have u22:=f fun p=>o197 g u9 p u13
 have u23:=t fun p=>o206 g p u14 u10
 have u24:=f fun p=>o95 g u15 u6 p
 have u25:=t fun p=>o560 g u4 p u16 u13
 have u26:=f fun p=>o151 g p u2 u17
 have u27:=t fun p=>o703 g p u18 a0 u3
 have u28:=f fun p=>o1095 g p u18 a0 u3
 have u29:=f fun p=>o238 g u19 a0 p
 have u30:=f fun p=>o335 g u25 p u23
 have u31:=f fun p=>o1063 g p u0 u1 u28
 have u32:=t fun p=>o699 g u0 p u29 u3
 have u33:=f fun p=>o955 g p u30 u22 u28
 have u34:=t fun p=>o630 g p u26 u6 u31
 have u35:=t fun p=>o230 g u5 p u32
 have u36:=f fun p=>o268 g p a1 u34
 have u37:=f fun p=>o431 g u20 u35 p
 have u38:=t fun p=>o463 g u36 u4 p u33
 have u39:=t fun p=>o473 g u36 p u24 u31
 have u40:=t fun p=>o677 g p u11 u37 u3
 have u41:=f fun p=>o311 g u39 p u27
 o842 g u38 u40 u41 u21
private lemma r135 (g:Ctx):T g 2 3 9→F g 4 5 10→T g 3 9 11→F g 0 1 2→T g 1 2 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>o1120 g p
 have u5:=t fun p=>o1121 g p
 have u6:=f fun p=>o1122 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=t fun p=>o830 g a0 p u0 u1
 have u12:=f fun p=>o218 g u0 u3 p
 have u13:=t fun p=>o843 g a0 a2 p u3
 have u14:=t fun p=>o898 g a2 p u0 u3
 have u15:=f fun p=>o96 g u6 u4 p
 have u16:=f fun p=>o419 g u7 u5 p
 have u17:=f fun p=>o217 g u12 u3 p
 have u18:=f fun p=>o312 g p u13 u5
 have u19:=f fun p=>o95 g u15 u4 p
 have u20:=f fun p=>o36 g a4 p u18
 have u21:=f fun p=>o39 g p u11 u18
 have u22:=f fun p=>o720 g p u14 a3 u18
 have u23:=t fun p=>o72 g p u19 a0
 have u24:=t fun p=>o835 g u13 u5 u20 p
 have u25:=t fun p=>o471 g a3 u21 u19 p
 have u26:=t fun p=>o472 g a3 u21 u19 p
 have u27:=t fun p=>o473 g a3 u21 u19 p
 have u28:=t fun p=>o172 g u24 u5 p
 have u29:=t fun p=>o1043 g u25 u0 u3 p
 have u30:=t fun p=>o1053 g u26 u0 u3 p
 have u31:=f fun p=>o307 g a4 p u28
 have u32:=f fun p=>o436 g u9 u29 p
 have u33:=t fun p=>o840 g a0 a2 u31 p
 have u34:=t fun p=>o545 g p u10 u32 u2
 have u35:=t fun p=>o1006 g u33 u30 a1 p
 have u36:=t fun p=>o750 g u34 u22 p u17
 have u37:=f fun p=>o445 g u35 p u8
 have u38:=f fun p=>o340 g u23 u36 p
 o1071 g u27 u38 u16 u37
private lemma r136 (g:Ctx):F g 6 8 10→F g 0 1 2→F g 3 4 6→T g 0 9 11→T g 3 11 12→F g 4 5 10→T g 6 11 13→T g 7 8 13→T g 6 9 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1116 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1119 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=t fun p=>r38 g p
 have u6:=f fun p=>r133 g p
 have u7:=t fun p=>o741 g a3 a1 u1 p
 have u8:=f fun p=>o418 g u4 u3 p
 have u9:=f fun p=>o419 g u4 u3 p
 have u10:=t fun p=>o141 g p u6 a4
 have u11:=f fun p=>o220 g a0 u8 p
 have u12:=t fun p=>o1071 g a8 a0 u9 p
 have u13:=t fun p=>o142 g p u6 u10
 have u14:=t fun p=>o1072 g a8 u11 p u0
 have u15:=f fun p=>o445 g p u12 u5
 have u16:=f fun p=>o422 g u4 p u14
 have u17:=f fun p=>o998 g p a6 a5 u15
 have u18:=f fun p=>o1004 g p a7 a5 u15
 have u19:=t fun p=>o859 g u7 a4 p u16
 have u20:=t fun p=>o747 g a3 p a2 u17
 have u21:=t fun p=>o897 g u13 p u18 u2
 have u22:=f fun p=>o312 g p u19 u3
 o719 g u20 u21 a1 u22
private lemma r137 (g:Ctx):T g 2 4 5→T g 3 9 11→T g 1 2 4→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=t fun p=>r127 g p
 have u11:=f fun p=>r133 g p
 have u12:=f fun p=>o268 g p a2 a0
 have u13:=f fun p=>o303 g a2 a0 p
 have u14:=f fun p=>o304 g a2 a0 p
 have u15:=t fun p=>r134 g p a2
 have u16:=t fun p=>o21 g u3 p a2
 have u17:=t fun p=>o22 g u3 p a2
 have u18:=t fun p=>o761 g a2 a0 u3 p
 have u19:=f fun p=>o218 g u0 u4 p
 have u20:=t fun p=>o898 g a1 p u0 u4
 have u21:=f fun p=>o190 g u1 p u5
 have u22:=t fun p=>o199 g u8 u6 p
 have u23:=f fun p=>o1 g u12 u3 p
 have u24:=f fun p=>o152 g u13 u5 p
 have u25:=f fun p=>r135 g p u14 a1 u12 a2
 have u26:=f fun p=>o823 g u17 p u7 u5
 have u27:=f fun p=>o334 g u18 p u1
 have u28:=f fun p=>o824 g u18 p u7 u5
 have u29:=f fun p=>o217 g u19 u4 p
 have u30:=f fun p=>o426 g u22 p u15
 have u31:=f fun p=>o28 g u3 u25 p
 have u32:=t fun p=>o461 g u12 u3 u25 p
 have u33:=t fun p=>o462 g u12 u3 u25 p
 have u34:=t fun p=>o463 g u12 u3 u25 p
 have u35:=f fun p=>o112 g u26 u24 p
 have u36:=f fun p=>o126 g u28 u21 p
 have u37:=t fun p=>o475 g u12 u31 p u11
 have u38:=t fun p=>o921 g u32 u26 p u11
 have u39:=t fun p=>o922 g u32 u27 u5 p
 have u40:=t fun p=>o937 g u33 u27 u5 p
 have u41:=t fun p=>o954 g u34 u27 u5 p
 have u42:=t fun p=>o459 g u12 u3 p u35
 have u43:=t fun p=>o460 g u12 u3 p u36
 have u44:=t fun p=>o984 g u38 p u0 u4
 have u45:=t fun p=>o1043 g u39 u0 u4 p
 have u46:=t fun p=>o1053 g u40 u0 u4 p
 have u47:=f fun p=>o337 g u42 u20 p
 have u48:=f fun p=>o345 g u43 p u6
 have u49:=f fun p=>o305 g a2 p u44
 have u50:=f fun p=>o314 g u16 p u44
 have u51:=f fun p=>o436 g u10 u45 p
 have u52:=f fun p=>r44 g p u45
 have u53:=t fun p=>o210 g u10 u46 p
 have u54:=t fun p=>o854 g u37 u49 p u29
 have u55:=t fun p=>o545 g p u11 u51 u2
 have u56:=t fun p=>o963 g u34 p u51 u2
 have u57:=t fun p=>o1073 g u41 p u51 u2
 have u58:=f fun p=>o443 g u53 p u9
 have u59:=t fun p=>o741 g u55 u12 u3 p
 have u60:=f fun p=>o342 g u42 p u57
 have u61:=t fun p=>o962 g u34 u48 p u58
 have u62:=t fun p=>o860 g u59 u56 p u30
 have u63:=t fun p=>o743 g u55 u23 p u60
 have u64:=t fun p=>o959 g u34 u60 p u52
 have u65:=t fun p=>r136 g p u12 u50 u55 u56 u14 u64 u61 u41
 have u66:=f fun p=>o317 g u63 p u65
 have u67:=t fun p=>o750 g u55 p u66 u29
 have u68:=t fun p=>o957 g u34 u66 p u58
 have u69:=t fun p=>o720 g u67 u20 u12 p
 have u70:=t fun p=>o997 g u54 u68 u14 p
 have u71:=f fun p=>o313 g u69 u62 p
 have u72:=f fun p=>o445 g u70 p u9
 o1067 g u41 u47 u71 u72
private lemma r138 (g:Ctx):T g 3 9 11→T g 1 2 4→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=t fun p=>r134 g p a1
 have u12:=f fun p=>r137 g p a0 a1
 have u13:=f fun p=>o218 g u0 u4 p
 have u14:=t fun p=>o898 g a0 p u0 u4
 have u15:=f fun p=>o190 g u1 p u5
 have u16:=f fun p=>o390 g p u7 u6
 have u17:=f fun p=>o399 g p u7 u6
 have u18:=t fun p=>o200 g u7 u9 p
 have u19:=f fun p=>o127 g u16 u15 p
 have u20:=t fun p=>o560 g u3 p u16 u15
 have u21:=f fun p=>o151 g p u1 u17
 have u22:=f fun p=>o821 g p u14 u12 u17
 have u23:=f fun p=>o124 g u19 u5 p
 have u24:=f fun p=>o53 g u20 p u12
 have u25:=t fun p=>o628 g u12 u21 u5 p
 have u26:=t fun p=>o629 g u12 u21 u5 p
 have u27:=t fun p=>o630 g u12 u21 u5 p
 have u28:=t fun p=>o631 g u12 u21 u5 p
 have u29:=t fun p=>o459 g p u3 u22 u23
 have u30:=t fun p=>o1043 g u25 u0 u4 p
 have u31:=t fun p=>o1053 g u26 u0 u4 p
 have u32:=t fun p=>o1064 g u27 u0 u4 p
 have u33:=f fun p=>o269 g u29 a1 p
 have u34:=f fun p=>o436 g u9 u30 p
 have u35:=t fun p=>o210 g u9 u31 p
 have u36:=f fun p=>o440 g u9 u32 p
 have u37:=t fun p=>o1037 g u9 u32 p u2
 have u38:=t fun p=>o623 g p u10 u34 u2
 have u39:=t fun p=>o1073 g u27 p u34 u2
 have u40:=f fun p=>o443 g u35 p u8
 have u41:=t fun p=>o1085 g u28 u13 p u36
 have u42:=t fun p=>o781 g u38 u3 u22 p
 have u43:=t fun p=>o1066 g u27 u0 p u40
 have u44:=t fun p=>o907 g u42 u39 u24 p
 have u45:=f fun p=>o298 g p u44 u37
 have u46:=f fun p=>o712 g u29 p u45 u17
 have u47:=t fun p=>o792 g u38 u46 p u4
 have u48:=t fun p=>o834 g u47 u6 u12 p
 have u49:=t fun p=>o877 g u47 u43 u33 p
 have u50:=f fun p=>o404 g u48 p u11
 have u51:=f fun p=>o412 g u49 p u8
 have u52:=t fun p=>o911 g u42 u39 p u50
 have u53:=t fun p=>o1034 g u18 u41 p u51
 o336 g u20 u52 u53
private lemma r139 (g:Ctx):T g 1 2 4→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r127 g p
 have u12:=f fun p=>r133 g p
 have u13:=f fun p=>r138 g p a0
 have u14:=f fun p=>o190 g u1 p u6
 have u15:=f fun p=>o96 g u8 u6 p
 have u16:=f fun p=>o399 g p u9 u7
 have u17:=t fun p=>o568 g u4 p u13 u12
 have u18:=t fun p=>o677 g u13 u12 p u2
 have u19:=f fun p=>o95 g u15 u6 p
 have u20:=f fun p=>o98 g u15 u14 p
 have u21:=f fun p=>o157 g u16 u14 p
 have u22:=t fun p=>o827 g u17 p u16 u14
 have u23:=f fun p=>o436 g u11 p u18
 have u24:=t fun p=>o72 g p u19 u17
 have u25:=t fun p=>o76 g p u20 u17
 have u26:=f fun p=>o152 g u21 u6 p
 have u27:=f fun p=>o268 g p a0 u22
 have u28:=t fun p=>o666 g p u0 u5 u23
 have u29:=t fun p=>o682 g p u0 u5 u23
 have u30:=f fun p=>o1043 g p u0 u5 u23
 have u31:=f fun p=>o345 g u25 p u7
 have u32:=f fun p=>o339 g u24 u28 p
 have u33:=f fun p=>o305 g a0 p u29
 have u34:=f fun p=>o170 g u26 u30 p
 have u35:=f fun p=>o867 g p u8 u6 u30
 have u36:=t fun p=>o635 g u33 u34 p u2
 have u37:=t fun p=>o465 g u27 u4 u35 p
 have u38:=t fun p=>o466 g u27 u4 u35 p
 have u39:=t fun p=>o1056 g u36 u0 u5 p
 have u40:=t fun p=>o967 g u37 u31 u5 p
 have u41:=t fun p=>o210 g u11 u39 p
 have u42:=f fun p=>o440 g u11 u40 p
 have u43:=t fun p=>o202 g u9 u41 p
 have u44:=t fun p=>o975 g u38 u13 p u42
 have u45:=f fun p=>o434 g u43 p u10
 o1057 g u3 u44 u32 u45
private lemma r140 (g:Ctx):F g 3 9 11→F g 0 1 2→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r127 g p
 have u11:=f fun p=>r133 g p
 have u12:=f fun p=>r139 g p
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=f fun p=>o190 g u1 p u6
 have u15:=f fun p=>o302 g p u9 u7
 have u16:=f fun p=>o390 g p u9 u7
 have u17:=f fun p=>o399 g p u9 u7
 have u18:=f fun p=>o419 g u9 u7 p
 have u19:=t fun p=>o677 g a0 u11 p u2
 have u20:=f fun p=>o2 g a1 u12 p
 have u21:=f fun p=>o217 g u13 u5 p
 have u22:=f fun p=>o17 g p u1 u15
 have u23:=f fun p=>o123 g p u1 u16
 have u24:=f fun p=>o157 g u17 u14 p
 have u25:=f fun p=>o436 g u10 p u19
 have u26:=f fun p=>o152 g u24 u6 p
 have u27:=t fun p=>o682 g p u0 u5 u25
 have u28:=f fun p=>o1043 g p u0 u5 u25
 have u29:=f fun p=>o195 g u6 u28 p
 have u30:=t fun p=>o489 g u20 p u26 u28
 have u31:=f fun p=>o867 g p u8 u6 u28
 have u32:=f fun p=>o917 g p u23 u6 u28
 have u33:=t fun p=>o542 g u22 u29 p u2
 have u34:=t fun p=>o465 g a1 u4 u31 p
 have u35:=t fun p=>o457 g a1 u4 p u32
 have u36:=t fun p=>o1056 g u33 u0 u5 p
 have u37:=f fun p=>o328 g u35 p u27
 have u38:=f fun p=>o438 g u10 u36 p
 have u39:=t fun p=>o651 g u37 p u21 u25
 have u40:=t fun p=>o968 g u34 a0 p u38
 have u41:=f fun p=>o321 g u30 u39 p
 o1047 g u3 u40 u41 u18
private lemma r141 (g:Ctx):F g 8 11 12→F g 0 1 2→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1118 g p
 have u2:=f fun p=>o1119 g p
 have u3:=f fun p=>o1120 g p
 have u4:=t fun p=>o1121 g p
 have u5:=f fun p=>o1122 g p
 have u6:=t fun p=>o1123 g p
 have u7:=t fun p=>r140 g p a1
 have u8:=t fun p=>o622 g p u0 u2 a0
 have u9:=t fun p=>o666 g p u0 u2 a0
 have u10:=f fun p=>o1043 g p u0 u2 a0
 have u11:=f fun p=>o96 g u5 u3 p
 have u12:=f fun p=>o390 g p u6 u4
 have u13:=f fun p=>o95 g u11 u3 p
 have u14:=f fun p=>o122 g p u9 u12
 have u15:=t fun p=>o471 g a1 p u13 u10
 have u16:=f fun p=>o922 g p u14 u3 u10
 have u17:=t fun p=>o38 g u15 u8 p
 have u18:=t fun p=>o461 g a1 u1 p u16
 have u19:=f fun p=>o312 g u17 p u4
 o843 g u18 u7 u19 u2
private lemma r142 (g:Ctx):F g 1 2 7→F g 0 1 2→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r127 g p
 have u11:=f fun p=>r133 g p
 have u12:=f fun p=>r139 g p
 have u13:=t fun p=>r140 g p a1
 have u14:=t fun p=>r141 g p a1
 have u15:=t fun p=>o474 g a1 a0 p u1
 have u16:=f fun p=>o190 g u2 p u6
 have u17:=f fun p=>o96 g u8 u6 p
 have u18:=f fun p=>o390 g p u9 u7
 have u19:=f fun p=>o399 g p u9 u7
 have u20:=f fun p=>o436 g u10 u14 p
 have u21:=t fun p=>o101 g p u0 u15
 have u22:=f fun p=>o95 g u17 u6 p
 have u23:=f fun p=>o127 g u18 u16 p
 have u24:=f fun p=>o157 g u19 u16 p
 have u25:=t fun p=>o545 g p u11 u20 u3
 have u26:=t fun p=>o687 g p u11 u20 u3
 have u27:=t fun p=>o102 g p u0 u21
 have u28:=f fun p=>o126 g u23 u16 p
 have u29:=f fun p=>o152 g u24 u6 p
 have u30:=f fun p=>o156 g u24 u16 p
 have u31:=t fun p=>o984 g u26 p u0 u5
 have u32:=f fun p=>o39 g p u27 a0
 have u33:=t fun p=>o460 g a1 u4 p u28
 have u34:=t fun p=>o468 g a1 u12 p u29
 have u35:=t fun p=>o469 g a1 u12 p u30
 have u36:=t fun p=>o473 g a1 u32 u22 p
 have u37:=f fun p=>o345 g u33 p u7
 have u38:=f fun p=>o357 g u35 p u7
 have u39:=t fun p=>o1073 g u36 p u20 u3
 have u40:=f fun p=>o890 g p u26 u37 u5
 have u41:=t fun p=>o897 g u13 p u38 u5
 have u42:=f fun p=>o355 g u34 p u39
 have u43:=t fun p=>o456 g a1 u4 p u40
 have u44:=f fun p=>o719 g p u41 a1 a0
 have u45:=f fun p=>o328 g u43 p u31
 o747 g u25 u44 u45 u42
private lemma r143 (g:Ctx):F g 0 1 2→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=f fun p=>r139 g p
 have u12:=t fun p=>r140 g p a0
 have u13:=t fun p=>r141 g p a0
 have u14:=t fun p=>r142 g p a0
 have u15:=f fun p=>o218 g u0 u4 p
 have u16:=f fun p=>o190 g u1 p u5
 have u17:=f fun p=>o390 g p u7 u6
 have u18:=f fun p=>o399 g p u7 u6
 have u19:=f fun p=>o2 g a0 u11 p
 have u20:=f fun p=>o436 g u9 u13 p
 have u21:=f fun p=>r44 g p u13
 have u22:=t fun p=>o26 g u3 p u14
 have u23:=t fun p=>o34 g u11 p u14
 have u24:=f fun p=>o312 g u14 p u6
 have u25:=f fun p=>o217 g u15 u4 p
 have u26:=f fun p=>o123 g p u1 u17
 have u27:=f fun p=>o127 g u17 u16 p
 have u28:=f fun p=>o157 g u18 u16 p
 have u29:=t fun p=>o545 g p u10 u20 u2
 have u30:=t fun p=>o687 g p u10 u20 u2
 have u31:=t fun p=>o697 g u0 u4 p u21
 have u32:=f fun p=>o318 g u22 p u6
 have u33:=f fun p=>o322 g u23 p u6
 have u34:=f fun p=>o843 g p u12 u24 u4
 have u35:=f fun p=>o124 g u27 u5 p
 have u36:=f fun p=>o152 g u28 u5 p
 have u37:=t fun p=>o984 g u30 p u0 u4
 have u38:=t fun p=>o210 g u9 u31 p
 have u39:=f fun p=>o890 g p u30 u32 u4
 have u40:=t fun p=>o897 g u12 p u33 u4
 have u41:=t fun p=>o463 g a0 u3 u34 p
 have u42:=t fun p=>o459 g a0 u3 p u35
 have u43:=t fun p=>o468 g a0 u11 p u36
 have u44:=f fun p=>o443 g u38 p u8
 have u45:=t fun p=>o456 g a0 u3 p u39
 have u46:=t fun p=>o108 g p u17 u40
 have u47:=t fun p=>o954 g u41 u26 u5 p
 have u48:=t fun p=>o963 g u41 p u20 u2
 have u49:=f fun p=>o839 g u42 p u24 u4
 have u50:=f fun p=>o846 g u43 p u24 u4
 have u51:=t fun p=>o962 g u41 u32 p u44
 have u52:=f fun p=>o328 g u45 p u37
 have u53:=f fun p=>o327 g u45 u46 p
 have u54:=t fun p=>o959 g u41 u49 p u21
 have u55:=t fun p=>o744 g u29 u19 p u50
 have u56:=t fun p=>o895 g u12 u52 p u25
 have u57:=t fun p=>r136 g p a0 u52 u29 u48 u53 u54 u51 u47
 o321 g u55 u56 u57
private lemma r144 (g:Ctx):T g 6 9 14→F g 2 5 10→T g 3 9 11→F g 3 7 8→F g 11 12 13→F g 2 4 9→F g 2 3 9→F g 4 7 10→F g 2 7 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=f fun p=>r139 g p
 have u12:=t fun p=>o1063 g a0 u0 u1 p
 have u13:=f fun p=>o262 g a4 u3 p
 have u14:=t fun p=>o1073 g a0 p a4 u3
 have u15:=f fun p=>o139 g a3 u5 p
 have u16:=f fun p=>o218 g u0 u5 p
 have u17:=t fun p=>o674 g a3 u5 p a4
 have u18:=t fun p=>o1064 g a0 u0 u5 p
 have u19:=f fun p=>o227 g u6 p u5
 have u20:=t fun p=>o189 g u2 u7 p
 have u21:=t fun p=>o199 g u7 u6 p
 have u22:=f fun p=>o418 g u7 u6 p
 have u23:=f fun p=>o419 g u7 u6 p
 have u24:=t fun p=>o623 g p u10 a4 u3
 have u25:=t fun p=>o636 g a5 p u10 a4
 have u26:=f fun p=>o261 g u13 u3 p
 have u27:=f fun p=>o217 g u16 u5 p
 have u28:=f fun p=>o437 g u9 u17 p
 have u29:=f fun p=>o440 g u9 u18 p
 have u30:=f fun p=>o140 g u15 u19 p
 have u31:=t fun p=>o193 g u20 u9 p
 have u32:=t fun p=>o1095 g u12 u22 p u3
 have u33:=t fun p=>o984 g u25 p u0 u5
 have u34:=t fun p=>o1036 g u9 u18 p u26
 have u35:=f fun p=>o249 g u10 u28 p
 have u36:=t fun p=>o784 g u24 u4 p u30
 have u37:=f fun p=>o426 g u21 p u32
 have u38:=t fun p=>o196 g u31 u34 p
 have u39:=f fun p=>o252 g u35 u29 p
 have u40:=f fun p=>o77 g u36 p a8
 have u41:=f fun p=>o988 g p u14 a7 u37
 have u42:=f fun p=>o417 g u38 p u8
 have u43:=t fun p=>o574 g u4 a6 p u39
 have u44:=t fun p=>o591 g u11 a5 p u39
 have u45:=t fun p=>o785 g u24 u11 p u41
 have u46:=t fun p=>o1016 g u44 p a4 u3
 have u47:=f fun p=>o902 g p u46 u40 u37
 have u48:=t fun p=>o780 g u24 u4 p u47
 have u49:=f fun p=>o328 g u48 p u33
 have u50:=t fun p=>o895 g a2 u49 p u27
 have u51:=t fun p=>o951 g u43 u49 p u42
 have u52:=f fun p=>o353 g u45 u50 p
 have u53:=t fun p=>o873 g u45 u51 a1 p
 have u54:=t fun p=>o1071 g a0 u52 u23 p
 o445 g u53 u54 u8
private lemma r145 (g:Ctx):T g 1 2 7→F g 11 12 13→T g 3 9 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r127 g p
 have u9:=f fun p=>r133 g p
 have u10:=f fun p=>r139 g p
 have u11:=t fun p=>r143 g p
 have u12:=t fun p=>o26 g u3 p a0
 have u13:=f fun p=>o218 g u0 u4 p
 have u14:=t fun p=>o694 g u0 u4 p a1
 have u15:=f fun p=>o190 g u1 p u5
 have u16:=f fun p=>o227 g u6 p u4
 have u17:=f fun p=>o312 g a0 p u6
 have u18:=t fun p=>o189 g u1 u7 p
 have u19:=f fun p=>o302 g p u7 u6
 have u20:=f fun p=>o364 g p u7 u6
 have u21:=f fun p=>o399 g p u7 u6
 have u22:=f fun p=>o418 g u7 u6 p
 have u23:=t fun p=>o623 g p u9 a1 u2
 have u24:=t fun p=>o687 g p u9 a1 u2
 have u25:=t fun p=>o35 g u10 p a0
 have u26:=f fun p=>o273 g u11 a0 p
 have u27:=f fun p=>o318 g u12 p u6
 have u28:=f fun p=>o217 g u13 u4 p
 have u29:=t fun p=>o209 g u8 u14 p
 have u30:=f fun p=>o843 g p a2 u17 u4
 have u31:=f fun p=>o17 g p u1 u19
 have u32:=f fun p=>o151 g p u1 u21
 have u33:=f fun p=>o157 g u21 u15 p
 have u34:=f fun p=>o849 g p u24 u17 u4
 have u35:=t fun p=>o984 g u24 p u0 u4
 have u36:=f fun p=>o847 g u25 p u17 u4
 have u37:=f fun p=>o99 g u20 u26 p
 have u38:=f fun p=>o890 g p u24 u27 u4
 have u39:=t fun p=>o194 g u18 u29 p
 have u40:=f fun p=>o152 g u33 u5 p
 have u41:=f fun p=>o173 g u36 u16 p
 have u42:=t fun p=>o788 g u23 u10 p u41
 have u43:=f fun p=>o91 g u42 p u26
 have u44:=f fun p=>r144 g p u37 a2 u27 a1 u34 u30 u43 u26
 have u45:=t fun p=>o541 g u31 u5 u44 p
 have u46:=t fun p=>o583 g u10 p u40 u44
 have u47:=f fun p=>o1011 g p u32 u5 u44
 have u48:=f fun p=>o1035 g u8 p u5 u44
 have u49:=t fun p=>o1112 g u45 u9 a1 p
 have u50:=t fun p=>o554 g u3 p u38 u47
 have u51:=f fun p=>o416 g u39 p u49
 have u52:=f fun p=>o328 g u50 p u35
 have u53:=t fun p=>o652 g u52 p u28 u48
 have u54:=t fun p=>o657 g u52 p u51 u2
 have u55:=f fun p=>o353 g u46 u53 p
 have u56:=t fun p=>o861 g u46 u54 u37 p
 have u57:=t fun p=>o703 g u55 u22 p u2
 o444 g u56 u57 u49
private lemma r146 (g:Ctx):F g 6 9 14→T g 2 7 8→T g 3 6 7→F g 11 12 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=f fun p=>o1122 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=f fun p=>r139 g p
 have u12:=t fun p=>r143 g p
 have u13:=f fun p=>o262 g a3 u2 p
 have u14:=t fun p=>o694 g u0 u4 p a3
 have u15:=f fun p=>o190 g u1 p u5
 have u16:=f fun p=>o372 g a1 u6 p
 have u17:=t fun p=>o593 g p u7 u5 a0
 have u18:=t fun p=>o640 g u7 u5 a0 p
 have u19:=f fun p=>o390 g p u8 u6
 have u20:=f fun p=>o261 g u13 u2 p
 have u21:=t fun p=>o209 g u9 u14 p
 have u22:=f fun p=>o400 g p u9 u14
 have u23:=f fun p=>o271 g u12 u17 p
 have u24:=t fun p=>o1112 g u18 u10 a3 p
 have u25:=f fun p=>o127 g u19 u15 p
 have u26:=t fun p=>o697 g u0 u4 p u20
 have u27:=f fun p=>o441 g u21 p u24
 have u28:=f fun p=>o124 g u25 u5 p
 have u29:=t fun p=>o699 g u0 p u27 u2
 have u30:=t fun p=>o564 g u3 p u28 a0
 have u31:=t fun p=>o865 g a1 u29 u23 p
 have u32:=f fun p=>o337 g u30 a2 p
 have u33:=f fun p=>o444 g u31 p u24
 have u34:=t fun p=>o701 g u32 p u33 u2
 have u35:=t fun p=>o703 g p u16 u33 u2
 r130 g u34 u11 u35 u26 u22
private lemma r147 (g:Ctx):F g 3 4 6→T g 6 8 10→T g 6 9 14→T g 0 9 11→T g 6 11 12→T g 7 8 13→T g 1 9 11→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=t fun p=>o1123 g p
 have u9:=t fun p=>r38 g p
 have u10:=t fun p=>r127 g p
 have u11:=f fun p=>r139 g p
 have u12:=t fun p=>o1063 g a2 u0 u1 p
 have u13:=f fun p=>o218 g u0 u5 p
 have u14:=t fun p=>o231 g u5 p a5
 have u15:=t fun p=>o801 g a6 p u0 u5
 have u16:=t fun p=>o898 g a7 p u0 u5
 have u17:=t fun p=>o1064 g a2 u0 u5 p
 have u18:=f fun p=>o190 g u2 p u6
 have u19:=f fun p=>o399 g p u8 u7
 have u20:=f fun p=>o418 g u8 u7 p
 have u21:=f fun p=>o217 g u13 u5 p
 have u22:=f fun p=>o401 g p u10 u14
 have u23:=f fun p=>o440 g u10 u17 p
 have u24:=t fun p=>o1037 g u10 u17 p u3
 have u25:=f fun p=>o157 g u19 u18 p
 have u26:=t fun p=>o578 g u11 p u19 u18
 have u27:=t fun p=>o1095 g u12 u20 p u3
 have u28:=t fun p=>o895 g a7 a0 p u21
 have u29:=f fun p=>r130 g p u11 a1 u14 u22
 have u30:=f fun p=>o152 g u25 u6 p
 have u31:=f fun p=>o350 g u26 p u24
 have u32:=f fun p=>o353 g p u28 a1
 have u33:=t fun p=>o550 g u4 p a0 u30
 have u34:=t fun p=>o584 g u11 u32 u30 p
 have u35:=t fun p=>o785 g a6 u11 u32 p
 have u36:=t fun p=>o1085 g u34 u13 p u23
 have u37:=t fun p=>o988 g u35 a4 p u29
 have u38:=f fun p=>o331 g u33 p u37
 have u39:=t fun p=>o897 g a7 u38 p u5
 have u40:=f fun p=>o357 g p u39 u7
 have u41:=f fun p=>o764 g p u16 u11 u40
 have u42:=t fun p=>o786 g a6 u11 u40 p
 have u43:=t fun p=>o796 g a6 u41 p u21
 have u44:=f fun p=>o340 g p u43 a1
 have u45:=t fun p=>o781 g a6 u4 u44 p
 have u46:=t fun p=>o907 g u45 a4 p u31
 have u47:=t fun p=>o913 g u45 a4 p u29
 have u48:=f fun p=>o280 g p u33 u46
 have u49:=f fun p=>o327 g u33 u46 p
 have u50:=t fun p=>o1004 g u39 a5 u49 p
 have u51:=f fun p=>o445 g u50 p u9
 have u52:=t fun p=>o1010 g u42 u36 p u51
 have u53:=f fun p=>o333 g u33 p u52
 have u54:=t fun p=>o909 g u45 a4 u53 p
 have u55:=f fun p=>o363 g p u54 u27
 have u56:=f fun p=>o775 g p u47 u11 u55
 have u57:=f fun p=>o778 g p a1 u11 u55
 have u58:=t fun p=>o797 g a6 u56 p u5
 have u59:=t fun p=>o745 g a3 p u57 u21
 have u60:=f fun p=>o345 g p u58 u7
 o717 g u59 u15 u48 u60
private lemma r148 (g:Ctx):T g 6 8 10→F g 11 12 13→T g 3 9 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=t fun p=>o1121 g p
 have u5:=t fun p=>o1123 g p
 have u6:=t fun p=>r38 g p
 have u7:=t fun p=>r127 g p
 have u8:=f fun p=>r133 g p
 have u9:=f fun p=>r139 g p
 have u10:=t fun p=>r143 g p
 have u11:=f fun p=>r145 g p a1 a2
 have u12:=f fun p=>o262 g a1 u1 p
 have u13:=f fun p=>o218 g u0 u3 p
 have u14:=t fun p=>o694 g u0 u3 p a1
 have u15:=t fun p=>o898 g a2 p u0 u3
 have u16:=f fun p=>o364 g p u5 u4
 have u17:=t fun p=>o545 g p u8 a1 u1
 have u18:=t fun p=>o623 g p u8 a1 u1
 have u19:=t fun p=>o687 g p u8 a1 u1
 have u20:=f fun p=>o261 g u12 u1 p
 have u21:=f fun p=>o217 g u13 u3 p
 have u22:=f fun p=>o400 g p u7 u14
 have u23:=t fun p=>o792 g u18 u11 p u3
 have u24:=t fun p=>o984 g u19 p u0 u3
 have u25:=t fun p=>o697 g u0 u3 p u20
 have u26:=f fun p=>o290 g p u23 u4
 have u27:=t fun p=>r146 g p u23 u15 a1
 have u28:=t fun p=>o210 g u7 u25 p
 have u29:=f fun p=>r130 g p u9 a0 u25 u22
 have u30:=t fun p=>o1073 g u27 p a1 u1
 have u31:=f fun p=>o443 g u28 p u6
 have u32:=t fun p=>o1066 g u27 u0 p u31
 have u33:=t fun p=>r147 g p a0 u27 u17 u30 u32 u18 a2
 have u34:=f fun p=>o328 g p u33 u24
 have u35:=f fun p=>o380 g u33 u24 p
 have u36:=f fun p=>o383 g u33 p a0
 have u37:=t fun p=>o780 g u18 u2 u34 p
 have u38:=t fun p=>o799 g u18 p u36 u21
 have u39:=t fun p=>o766 g u38 u24 u2 p
 have u40:=t fun p=>o767 g u38 u24 p u16
 have u41:=f fun p=>o5 g p u39 u26
 have u42:=f fun p=>o345 g u39 p u4
 have u43:=f fun p=>o271 g u10 u40 p
 have u44:=t fun p=>o751 g u17 p u42 u3
 have u45:=f fun p=>o890 g p u19 u42 u3
 have u46:=t fun p=>o878 g u23 u32 u43 p
 have u47:=t fun p=>o503 g u41 u34 u45 p
 have u48:=f fun p=>o445 g u46 p u6
 have u49:=t fun p=>o1016 g u47 p a1 u1
 have u50:=t fun p=>o1067 g u27 u35 p u48
 have u51:=t fun p=>o902 g u37 u49 p u29
 o296 g u44 u51 u50
private lemma r149 (g:Ctx):T g 3 4 6→F g 5 10 12→F g 7 8 12→F g 11 12 13→F g 1 4 6→T g 6 11 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=f fun p=>r133 g p
 have u9:=f fun p=>o384 g a0 p a5
 have u10:=t fun p=>o614 g a4 p u0 a2
 have u11:=f fun p=>o190 g u1 p u5
 have u12:=f fun p=>o390 g p u7 u6
 have u13:=t fun p=>o545 g p u8 a3 u2
 have u14:=t fun p=>o623 g p u8 a3 u2
 have u15:=f fun p=>o49 g a4 u9 p
 have u16:=t fun p=>o111 g a0 u10 p
 have u17:=f fun p=>o328 g p a0 u10
 have u18:=t fun p=>o560 g u3 p u12 u11
 have u19:=t fun p=>o744 g u13 p a4 u9
 have u20:=t fun p=>o621 g u15 p a3 u2
 have u21:=f fun p=>o386 g u16 p u6
 have u22:=t fun p=>o780 g u14 u3 u17 p
 have u23:=t fun p=>o800 g u14 p u21 u4
 have u24:=t fun p=>o900 g u22 u20 p a1
 have u25:=t fun p=>o901 g u22 u20 p a2
 have u26:=f fun p=>o282 g p u18 u24
 have u27:=f fun p=>o345 g p u25 u6
 o715 g u19 u23 u26 u27
private lemma r150 (g:Ctx):F g 2 3 7→T g 2 3 4→F g 11 12 13→F g 5 10 12→F g 4 5 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1118 g p
 have u3:=f fun p=>o1119 g p
 have u4:=f fun p=>r133 g p
 have u5:=f fun p=>r139 g p
 have u6:=f fun p=>o58 g a1 p a0
 have u7:=f fun p=>o218 g u0 u3 p
 have u8:=t fun p=>o623 g p u4 a2 u1
 have u9:=t fun p=>o702 g u7 p a2 u1
 have u10:=t fun p=>o782 g u8 u2 a0 p
 have u11:=t fun p=>o786 g u8 u5 u6 p
 have u12:=t fun p=>o914 g u10 u9 p a4
 have u13:=t fun p=>o990 g u11 u9 p a3
 o327 g a1 u12 u13
private lemma r151 (g:Ctx):F g 2 4 6→T g 1 3 7→T g 0 1 3→F g 7 8 12→T g 6 11 12→F g 11 12 13→F g 5 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1115 g p
 have u1:=f fun p=>o1116 g p
 have u2:=f fun p=>o1120 g p
 have u3:=t fun p=>o1121 g p
 have u4:=t fun p=>o1123 g p
 have u5:=f fun p=>r133 g p
 have u6:=f fun p=>r139 g p
 have u7:=f fun p=>o190 g u0 p u2
 have u8:=f fun p=>o399 g p u4 u3
 have u9:=t fun p=>o623 g p u5 a5 u1
 have u10:=t fun p=>r74 g a5 u6 a0 p a6 u5
 have u11:=t fun p=>o578 g u6 p u8 u7
 have u12:=t fun p=>o785 g u9 u6 a0 p
 have u13:=f fun p=>o285 g p u11 u10
 have u14:=t fun p=>o987 g u12 a4 p a3
 have u15:=t fun p=>o713 g a2 a1 u13 p
 o357 g u15 u14 u3
private lemma r152 (g:Ctx):F g 11 12 13→T g 3 9 11→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=f fun p=>o1118 g p
 have u4:=f fun p=>o1119 g p
 have u5:=f fun p=>o1120 g p
 have u6:=t fun p=>o1121 g p
 have u7:=t fun p=>o1123 g p
 have u8:=t fun p=>r38 g p
 have u9:=t fun p=>r127 g p
 have u10:=f fun p=>r133 g p
 have u11:=f fun p=>r139 g p
 have u12:=t fun p=>r143 g p
 have u13:=f fun p=>r145 g p a0 a1
 have u14:=f fun p=>r148 g p a0 a1
 have u15:=f fun p=>o262 g a0 u2 p
 have u16:=t fun p=>o898 g a1 p u0 u4
 have u17:=f fun p=>o190 g u1 p u5
 have u18:=f fun p=>o364 g p u7 u6
 have u19:=f fun p=>o399 g p u7 u6
 have u20:=f fun p=>o418 g u7 u6 p
 have u21:=f fun p=>o419 g u7 u6 p
 have u22:=t fun p=>o545 g p u10 a0 u2
 have u23:=t fun p=>o623 g p u10 a0 u2
 have u24:=t fun p=>o646 g p u10 a0 u2
 have u25:=t fun p=>o687 g p u10 a0 u2
 have u26:=f fun p=>o261 g u15 u2 p
 have u27:=f fun p=>o157 g u19 u17 p
 have u28:=t fun p=>o578 g u11 p u19 u17
 have u29:=f fun p=>o220 g u14 u20 p
 have u30:=t fun p=>o792 g u23 u13 p u4
 have u31:=t fun p=>o855 g u24 p u0 u4
 have u32:=t fun p=>o984 g u25 p u0 u4
 have u33:=t fun p=>o697 g u0 u4 p u26
 have u34:=f fun p=>o152 g u27 u5 p
 have u35:=t fun p=>r146 g p u30 u16 a0
 have u36:=t fun p=>o210 g u9 u33 p
 have u37:=t fun p=>o1064 g u35 u0 u4 p
 have u38:=t fun p=>o1071 g u35 u14 u21 p
 have u39:=t fun p=>o1072 g u35 u29 p u2
 have u40:=t fun p=>o1073 g u35 p a0 u2
 have u41:=f fun p=>o443 g u36 p u8
 have u42:=t fun p=>o1037 g u9 u37 p u2
 have u43:=f fun p=>o445 g p u38 u8
 have u44:=f fun p=>o373 g u30 p u39
 have u45:=t fun p=>o1066 g u35 u0 p u41
 have u46:=f fun p=>o350 g u28 p u42
 have u47:=f fun p=>o212 g p u42 u43
 have u48:=t fun p=>o878 g u30 u45 p u43
 have u49:=f fun p=>o271 g u12 p u48
 have u50:=f fun p=>o765 g p u16 u49 u18
 have u51:=f fun p=>o767 g p u32 u49 u18
 have u52:=f fun p=>r149 g p u47 u44 a0 u51 u40
 have u53:=t fun p=>o550 g u3 p u52 u34
 have u54:=t fun p=>r150 g p u53 a0 u47 u46
 have u55:=f fun p=>o345 g u54 p u6
 have u56:=t fun p=>o797 g u23 p u55 u4
 have u57:=f fun p=>o912 g p u40 u55 u44
 have u58:=t fun p=>o743 g u22 p u50 u57
 have u59:=t fun p=>r151 g p u56 u58 u44 u40 a0 u47
 have u60:=t fun p=>o83 g u59 u31 p
 have u61:=f fun p=>o355 g u59 p u40
 have u62:=f fun p=>o357 g u60 p u6
 have u63:=t fun p=>o794 g u23 p u52 u61
 have u64:=t fun p=>o897 g a1 p u62 u4
 o276 g u58 u63 u64
private lemma r153 (g:Ctx):F g 3 4 6→T g 3 9 11→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r127 g p
 have u12:=f fun p=>r139 g p
 have u13:=t fun p=>r143 g p
 have u14:=t fun p=>r152 g p a1
 have u15:=t fun p=>o648 g a0 p u0 u1
 have u16:=f fun p=>o218 g u0 u5 p
 have u17:=f fun p=>o190 g u2 p u6
 have u18:=f fun p=>o96 g u8 u6 p
 have u19:=f fun p=>o302 g p u9 u7
 have u20:=f fun p=>o323 g p u9 u7
 have u21:=f fun p=>o399 g p u9 u7
 have u22:=f fun p=>o419 g u9 u7 p
 have u23:=f fun p=>o421 g u9 u7 p
 have u24:=f fun p=>o436 g u11 p u14
 have u25:=f fun p=>o217 g u16 u5 p
 have u26:=f fun p=>o95 g u18 u6 p
 have u27:=f fun p=>o17 g p u2 u19
 have u28:=f fun p=>o50 g p u2 u20
 have u29:=f fun p=>o150 g p u15 u21
 have u30:=f fun p=>o157 g u21 u17 p
 have u31:=t fun p=>o644 g p u0 u5 u24
 have u32:=f fun p=>o1043 g p u0 u5 u24
 have u33:=t fun p=>o651 g a0 p u25 u24
 have u34:=f fun p=>o152 g u30 u6 p
 have u35:=f fun p=>o272 g u13 p u31
 have u36:=f fun p=>o105 g u26 u32 p
 have u37:=f fun p=>o195 g u6 u32 p
 have u38:=t fun p=>o538 g u27 u6 u32 p
 have u39:=t fun p=>o592 g p u8 u6 u32
 have u40:=t fun p=>o647 g p u29 u6 u32
 have u41:=f fun p=>o805 g p u28 u6 u32
 have u42:=t fun p=>o582 g u12 p u34 u32
 have u43:=t fun p=>o601 g p a0 u34 u32
 have u44:=t fun p=>o596 g u35 u36 p u3
 have u45:=f fun p=>o271 g u13 u39 p
 have u46:=f fun p=>o353 g u42 u33 p
 have u47:=f fun p=>o274 g p u43 u40
 have u48:=t fun p=>o1056 g u44 u0 u5 p
 have u49:=f fun p=>o1047 g u4 p u46 u22
 have u50:=f fun p=>o1081 g p u10 u46 u23
 have u51:=f fun p=>o439 g u11 u48 p
 have u52:=f fun p=>o1109 g u38 p u49 u51
 have u53:=t fun p=>o488 g u47 u41 p u52
 have u54:=t fun p=>o543 g u27 u37 p u52
 have u55:=t fun p=>o964 g u53 a0 p u50
 have u56:=t fun p=>o1074 g u54 u46 u22 p
 have u57:=t fun p=>o873 g u42 u55 u45 p
 o445 g u57 u56 u10
private lemma r154 (g:Ctx):T g 3 9 11→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=t fun p=>o1115 g p
 have u2:=f fun p=>o1116 g p
 have u3:=t fun p=>o1117 g p
 have u4:=f fun p=>o1118 g p
 have u5:=f fun p=>o1119 g p
 have u6:=f fun p=>o1120 g p
 have u7:=t fun p=>o1121 g p
 have u8:=f fun p=>o1122 g p
 have u9:=t fun p=>o1123 g p
 have u10:=t fun p=>r38 g p
 have u11:=t fun p=>r127 g p
 have u12:=t fun p=>r143 g p
 have u13:=t fun p=>r152 g p a0
 have u14:=t fun p=>r153 g p a0
 have u15:=t fun p=>o898 g a0 p u0 u5
 have u16:=f fun p=>o190 g u1 p u6
 have u17:=f fun p=>o96 g u8 u6 p
 have u18:=f fun p=>o390 g p u9 u7
 have u19:=f fun p=>o399 g p u9 u7
 have u20:=f fun p=>o436 g u11 p u13
 have u21:=t fun p=>o110 g u14 u15 p
 have u22:=f fun p=>o95 g u17 u6 p
 have u23:=f fun p=>o122 g p u15 u18
 have u24:=f fun p=>o127 g u18 u16 p
 have u25:=f fun p=>o151 g p u1 u19
 have u26:=t fun p=>o644 g p u0 u5 u20
 have u27:=t fun p=>o682 g p u0 u5 u20
 have u28:=f fun p=>o1043 g p u0 u5 u20
 have u29:=f fun p=>o386 g u21 p u7
 have u30:=f fun p=>o124 g u24 u6 p
 have u31:=f fun p=>o272 g u12 p u26
 have u32:=f fun p=>o328 g p u14 u27
 have u33:=f fun p=>o382 g u14 u27 p
 have u34:=f fun p=>o105 g u22 u28 p
 have u35:=f fun p=>o917 g p u23 u6 u28
 have u36:=f fun p=>o994 g p u25 u6 u28
 have u37:=t fun p=>o562 g u4 p u30 u28
 have u38:=t fun p=>o596 g u31 u34 p u2
 have u39:=t fun p=>o556 g u4 u32 u35 p
 have u40:=t fun p=>o557 g u4 u32 u35 p
 have u41:=t fun p=>o553 g u4 u32 p u36
 have u42:=t fun p=>o70 g u37 u26 p
 have u43:=t fun p=>o1056 g u38 u0 u5 p
 have u44:=t fun p=>o1019 g u39 u29 u5 p
 have u45:=f fun p=>o345 g u42 p u7
 have u46:=t fun p=>o210 g u11 u43 p
 have u47:=f fun p=>o440 g u11 u44 p
 have u48:=f fun p=>o890 g u41 p u45 u5
 have u49:=t fun p=>o202 g u9 u46 p
 have u50:=t fun p=>o1028 g u40 u48 p u47
 have u51:=f fun p=>o434 g u49 p u10
 o1057 g u3 u50 u33 u51
private lemma r155 (g:Ctx):F g 2 3 4→False:=
 fun a0=>
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r38 g p
 have u12:=t fun p=>r127 g p
 have u13:=f fun p=>r133 g p
 have u14:=t fun p=>r143 g p
 have u15:=f fun p=>r154 g p
 have u16:=f fun p=>o190 g u2 p u7
 have u17:=f fun p=>o96 g u9 u7 p
 have u18:=f fun p=>o302 g p u10 u8
 have u19:=f fun p=>o390 g p u10 u8
 have u20:=t fun p=>o568 g u5 p u15 u13
 have u21:=t fun p=>o677 g u15 u13 p u3
 have u22:=f fun p=>o95 g u17 u7 p
 have u23:=f fun p=>o98 g u17 u16 p
 have u24:=f fun p=>o123 g p u2 u19
 have u25:=t fun p=>o59 g a0 p u20
 have u26:=t fun p=>o61 g a0 p u20
 have u27:=f fun p=>o728 g p u20 u18 u16
 have u28:=t fun p=>o830 g u20 p u0 u1
 have u29:=f fun p=>o436 g u12 p u21
 have u30:=t fun p=>o72 g p u22 u20
 have u31:=t fun p=>o76 g p u23 u20
 have u32:=t fun p=>o90 g p u23 u25
 have u33:=t fun p=>o886 g u26 p u0 u1
 have u34:=f fun p=>o272 g u14 p u28
 have u35:=f fun p=>o1043 g p u0 u6 u29
 have u36:=f fun p=>o345 g u31 p u8
 have u37:=f fun p=>o357 g u32 p u8
 have u38:=f fun p=>o339 g u30 u33 p
 have u39:=f fun p=>o105 g u22 u35 p
 have u40:=f fun p=>o917 g p u24 u7 u35
 have u41:=f fun p=>o890 g u26 p u36 u6
 have u42:=t fun p=>o596 g u34 u39 p u3
 have u43:=t fun p=>o505 g u27 a0 u40 p
 have u44:=t fun p=>o506 g u27 a0 u40 p
 have u45:=t fun p=>o1056 g u42 u0 u6 p
 have u46:=t fun p=>o1019 g u43 u37 u6 p
 have u47:=t fun p=>o210 g u12 u45 p
 have u48:=f fun p=>o440 g u12 u46 p
 have u49:=t fun p=>o202 g u10 u47 p
 have u50:=t fun p=>o1028 g u44 u41 p u48
 have u51:=f fun p=>o434 g u49 p u11
 o1057 g u4 u50 u38 u51
private lemma r156 (g:Ctx):False:=
 have u0:=f fun p=>o1113 g p
 have u1:=f fun p=>o1114 g p
 have u2:=t fun p=>o1115 g p
 have u3:=f fun p=>o1116 g p
 have u4:=t fun p=>o1117 g p
 have u5:=f fun p=>o1118 g p
 have u6:=f fun p=>o1119 g p
 have u7:=f fun p=>o1120 g p
 have u8:=t fun p=>o1121 g p
 have u9:=f fun p=>o1122 g p
 have u10:=t fun p=>o1123 g p
 have u11:=t fun p=>r127 g p
 have u12:=f fun p=>r133 g p
 have u13:=f fun p=>r139 g p
 have u14:=t fun p=>r143 g p
 have u15:=f fun p=>r154 g p
 have u16:=t fun p=>r155 g p
 have u17:=f fun p=>o218 g u0 u6 p
 have u18:=f fun p=>o190 g u2 p u7
 have u19:=f fun p=>o96 g u9 u7 p
 have u20:=f fun p=>o302 g p u10 u8
 have u21:=f fun p=>o399 g p u10 u8
 have u22:=f fun p=>o419 g u10 u8 p
 have u23:=t fun p=>o568 g u5 p u15 u12
 have u24:=t fun p=>o677 g u15 u12 p u3
 have u25:=f fun p=>o217 g u17 u6 p
 have u26:=f fun p=>o95 g u19 u7 p
 have u27:=f fun p=>o17 g p u2 u20
 have u28:=f fun p=>o151 g p u2 u21
 have u29:=f fun p=>o157 g u21 u18 p
 have u30:=t fun p=>o830 g u23 p u0 u1
 have u31:=f fun p=>o436 g u11 p u24
 have u32:=f fun p=>o152 g u29 u7 p
 have u33:=f fun p=>o272 g u14 p u30
 have u34:=t fun p=>o682 g p u0 u6 u31
 have u35:=f fun p=>o1043 g p u0 u6 u31
 have u36:=f fun p=>o328 g u16 p u34
 have u37:=f fun p=>o105 g u26 u35 p
 have u38:=t fun p=>o538 g u27 u7 u35 p
 have u39:=t fun p=>o582 g u13 p u32 u35
 have u40:=t fun p=>o647 g p u28 u7 u35
 have u41:=f fun p=>o803 g p u33 u26 u35
 have u42:=t fun p=>o601 g p u36 u32 u35
 have u43:=t fun p=>o651 g u36 p u25 u31
 have u44:=t fun p=>o596 g u33 u37 p u3
 have u45:=f fun p=>o274 g p u42 u40
 have u46:=f fun p=>o353 g u39 u43 p
 have u47:=t fun p=>o1056 g u44 u0 u6 p
 have u48:=f fun p=>o1047 g u4 p u46 u22
 have u49:=f fun p=>o438 g u11 u47 p
 have u50:=f fun p=>o439 g u11 u47 p
 have u51:=f fun p=>o968 g p u15 u48 u49
 have u52:=f fun p=>o1109 g u38 p u48 u50
 o488 g u45 u41 u51 u52

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  by_contra hnc
  exact r156 ⟨h, mono_of_packet hp, hnc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3.main
