import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4`

Direct kernel-checked term-mode RUP refutation (240 learned clauses, 7589
unit-propagation steps) showing that no 16-element rank-3 signotope satisfying the case hypotheses
can avoid `cupCap6`. Uses no `native_decide`, no `sorry`, default heartbeats, and standard axioms only.
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4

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
  p15 : ¬ (h 5 7 8 = true)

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
private lemma hn15 (g : Ctx) (x0 : T g 5 7 8) : False := g.p15 x0

private lemma l0_1 : (0 : Fin 16) < 1 := by omega
private lemma l0_2 : (0 : Fin 16) < 2 := by omega
private lemma l0_3 : (0 : Fin 16) < 3 := by omega
private lemma l0_4 : (0 : Fin 16) < 4 := by omega
private lemma l0_5 : (0 : Fin 16) < 5 := by omega
private lemma l0_7 : (0 : Fin 16) < 7 := by omega
private lemma l0_9 : (0 : Fin 16) < 9 := by omega
private lemma l0_11 : (0 : Fin 16) < 11 := by omega
private lemma l1_2 : (1 : Fin 16) < 2 := by omega
private lemma l1_3 : (1 : Fin 16) < 3 := by omega
private lemma l1_4 : (1 : Fin 16) < 4 := by omega
private lemma l1_5 : (1 : Fin 16) < 5 := by omega
private lemma l1_6 : (1 : Fin 16) < 6 := by omega
private lemma l1_7 : (1 : Fin 16) < 7 := by omega
private lemma l1_9 : (1 : Fin 16) < 9 := by omega
private lemma l1_11 : (1 : Fin 16) < 11 := by omega
private lemma l1_12 : (1 : Fin 16) < 12 := by omega
private lemma l2_3 : (2 : Fin 16) < 3 := by omega
private lemma l2_4 : (2 : Fin 16) < 4 := by omega
private lemma l2_5 : (2 : Fin 16) < 5 := by omega
private lemma l2_6 : (2 : Fin 16) < 6 := by omega
private lemma l2_7 : (2 : Fin 16) < 7 := by omega
private lemma l2_8 : (2 : Fin 16) < 8 := by omega
private lemma l2_9 : (2 : Fin 16) < 9 := by omega
private lemma l2_11 : (2 : Fin 16) < 11 := by omega
private lemma l2_12 : (2 : Fin 16) < 12 := by omega
private lemma l3_4 : (3 : Fin 16) < 4 := by omega
private lemma l3_5 : (3 : Fin 16) < 5 := by omega
private lemma l3_6 : (3 : Fin 16) < 6 := by omega
private lemma l3_7 : (3 : Fin 16) < 7 := by omega
private lemma l3_8 : (3 : Fin 16) < 8 := by omega
private lemma l3_9 : (3 : Fin 16) < 9 := by omega
private lemma l3_10 : (3 : Fin 16) < 10 := by omega
private lemma l3_11 : (3 : Fin 16) < 11 := by omega
private lemma l3_12 : (3 : Fin 16) < 12 := by omega
private lemma l3_13 : (3 : Fin 16) < 13 := by omega
private lemma l3_14 : (3 : Fin 16) < 14 := by omega
private lemma l4_5 : (4 : Fin 16) < 5 := by omega
private lemma l4_6 : (4 : Fin 16) < 6 := by omega
private lemma l4_7 : (4 : Fin 16) < 7 := by omega
private lemma l4_8 : (4 : Fin 16) < 8 := by omega
private lemma l4_9 : (4 : Fin 16) < 9 := by omega
private lemma l4_10 : (4 : Fin 16) < 10 := by omega
private lemma l4_11 : (4 : Fin 16) < 11 := by omega
private lemma l4_12 : (4 : Fin 16) < 12 := by omega
private lemma l4_13 : (4 : Fin 16) < 13 := by omega
private lemma l4_14 : (4 : Fin 16) < 14 := by omega
private lemma l4_15 : (4 : Fin 16) < 15 := by omega
private lemma l5_6 : (5 : Fin 16) < 6 := by omega
private lemma l5_7 : (5 : Fin 16) < 7 := by omega
private lemma l5_8 : (5 : Fin 16) < 8 := by omega
private lemma l5_9 : (5 : Fin 16) < 9 := by omega
private lemma l5_10 : (5 : Fin 16) < 10 := by omega
private lemma l5_11 : (5 : Fin 16) < 11 := by omega
private lemma l5_12 : (5 : Fin 16) < 12 := by omega
private lemma l5_13 : (5 : Fin 16) < 13 := by omega
private lemma l6_7 : (6 : Fin 16) < 7 := by omega
private lemma l6_8 : (6 : Fin 16) < 8 := by omega
private lemma l6_9 : (6 : Fin 16) < 9 := by omega
private lemma l6_10 : (6 : Fin 16) < 10 := by omega
private lemma l6_11 : (6 : Fin 16) < 11 := by omega
private lemma l6_12 : (6 : Fin 16) < 12 := by omega
private lemma l6_13 : (6 : Fin 16) < 13 := by omega
private lemma l6_14 : (6 : Fin 16) < 14 := by omega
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

private lemma o0 (g:Ctx):F g 0 1 2→F g 1 2 3→T g 0 1 3→False:=m3F g 0 1 2 3 l0_1 l1_2 l2_3
private lemma o1 (g:Ctx):T g 0 1 2→T g 0 2 5→F g 0 1 5→False:=m1T g 0 1 2 5 l0_1 l1_2 l2_5
private lemma o2 (g:Ctx):F g 0 1 3→F g 1 3 4→T g 0 1 4→False:=m3F g 0 1 3 4 l0_1 l1_3 l3_4
private lemma o3 (g:Ctx):F g 0 1 3→F g 1 3 6→T g 0 1 6→False:=m3F g 0 1 3 6 l0_1 l1_3 l3_6
private lemma o4 (g:Ctx):F g 0 1 3→F g 1 3 9→T g 0 1 9→False:=m3F g 0 1 3 9 l0_1 l1_3 l3_9
private lemma o5 (g:Ctx):F g 0 1 9→F g 1 4 9→T g 0 4 9→False:=m2F g 0 1 4 9 l0_1 l1_4 l4_9
private lemma o6 (g:Ctx):F g 0 1 4→F g 1 4 9→T g 0 1 9→False:=m3F g 0 1 4 9 l0_1 l1_4 l4_9
private lemma o7 (g:Ctx):F g 0 1 9→F g 1 9 12→T g 0 1 12→False:=m3F g 0 1 9 12 l0_1 l1_9 l9_12
private lemma o8 (g:Ctx):F g 0 2 3→F g 2 3 4→T g 0 2 4→False:=m3F g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o9 (g:Ctx):T g 0 2 3→T g 2 3 4→F g 0 2 4→False:=m3T g 0 2 3 4 l0_2 l2_3 l3_4
private lemma o10 (g:Ctx):F g 0 2 4→F g 0 4 5→T g 0 2 5→False:=m1F g 0 2 4 5 l0_2 l2_4 l4_5
private lemma o11 (g:Ctx):T g 0 2 5→T g 0 5 7→F g 0 2 7→False:=m1T g 0 2 5 7 l0_2 l2_5 l5_7
private lemma o12 (g:Ctx):T g 0 2 5→T g 2 5 7→F g 0 2 7→False:=m3T g 0 2 5 7 l0_2 l2_5 l5_7
private lemma o13 (g:Ctx):F g 0 3 4→F g 3 4 6→T g 0 3 6→False:=m3F g 0 3 4 6 l0_3 l3_4 l4_6
private lemma o14 (g:Ctx):F g 0 3 9→F g 3 9 12→T g 0 3 12→False:=m3F g 0 3 9 12 l0_3 l3_9 l9_12
private lemma o15 (g:Ctx):T g 0 4 5→T g 0 5 7→F g 0 4 7→False:=m1T g 0 4 5 7 l0_4 l4_5 l5_7
private lemma o16 (g:Ctx):F g 0 4 9→F g 4 9 11→T g 0 4 11→False:=m3F g 0 4 9 11 l0_4 l4_9 l9_11
private lemma o17 (g:Ctx):F g 0 4 9→F g 0 9 12→T g 0 4 12→False:=m1F g 0 4 9 12 l0_4 l4_9 l9_12
private lemma o18 (g:Ctx):F g 1 2 3→F g 1 3 4→T g 1 2 4→False:=m1F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o19 (g:Ctx):F g 1 2 4→F g 2 3 4→T g 1 3 4→False:=m2F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o20 (g:Ctx):F g 1 2 3→F g 2 3 4→T g 1 2 4→False:=m3F g 1 2 3 4 l1_2 l2_3 l3_4
private lemma o21 (g:Ctx):F g 1 2 3→F g 1 3 5→T g 1 2 5→False:=m1F g 1 2 3 5 l1_2 l2_3 l3_5
private lemma o22 (g:Ctx):T g 1 2 5→T g 2 3 5→F g 1 3 5→False:=m2T g 1 2 3 5 l1_2 l2_3 l3_5
private lemma o23 (g:Ctx):F g 1 2 3→F g 2 3 5→T g 1 2 5→False:=m3F g 1 2 3 5 l1_2 l2_3 l3_5
private lemma o24 (g:Ctx):F g 1 2 3→F g 1 3 6→T g 1 2 6→False:=m1F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o25 (g:Ctx):F g 1 2 3→F g 2 3 6→T g 1 2 6→False:=m3F g 1 2 3 6 l1_2 l2_3 l3_6
private lemma o26 (g:Ctx):F g 1 2 3→F g 1 3 7→T g 1 2 7→False:=m1F g 1 2 3 7 l1_2 l2_3 l3_7
private lemma o27 (g:Ctx):F g 1 2 3→F g 1 3 9→T g 1 2 9→False:=m1F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o28 (g:Ctx):F g 1 2 9→F g 2 3 9→T g 1 3 9→False:=m2F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o29 (g:Ctx):F g 1 2 3→F g 2 3 9→T g 1 2 9→False:=m3F g 1 2 3 9 l1_2 l2_3 l3_9
private lemma o30 (g:Ctx):F g 1 2 3→F g 2 3 11→T g 1 2 11→False:=m3F g 1 2 3 11 l1_2 l2_3 l3_11
private lemma o31 (g:Ctx):F g 1 2 3→F g 2 3 12→T g 1 2 12→False:=m3F g 1 2 3 12 l1_2 l2_3 l3_12
private lemma o32 (g:Ctx):F g 1 2 4→F g 1 4 5→T g 1 2 5→False:=m1F g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o33 (g:Ctx):T g 1 2 4→T g 1 4 5→F g 1 2 5→False:=m1T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o34 (g:Ctx):T g 1 2 4→T g 2 4 5→F g 1 2 5→False:=m3T g 1 2 4 5 l1_2 l2_4 l4_5
private lemma o35 (g:Ctx):T g 1 2 4→T g 1 4 6→F g 1 2 6→False:=m1T g 1 2 4 6 l1_2 l2_4 l4_6
private lemma o36 (g:Ctx):T g 1 2 4→T g 2 4 6→F g 1 2 6→False:=m3T g 1 2 4 6 l1_2 l2_4 l4_6
private lemma o37 (g:Ctx):T g 1 2 4→T g 2 4 8→F g 1 2 8→False:=m3T g 1 2 4 8 l1_2 l2_4 l4_8
private lemma o38 (g:Ctx):F g 1 2 5→F g 2 5 6→T g 1 2 6→False:=m3F g 1 2 5 6 l1_2 l2_5 l5_6
private lemma o39 (g:Ctx):T g 1 2 5→T g 1 5 7→F g 1 2 7→False:=m1T g 1 2 5 7 l1_2 l2_5 l5_7
private lemma o40 (g:Ctx):T g 1 2 5→T g 2 5 7→F g 1 2 7→False:=m3T g 1 2 5 7 l1_2 l2_5 l5_7
private lemma o41 (g:Ctx):T g 1 2 5→T g 2 5 8→F g 1 2 8→False:=m3T g 1 2 5 8 l1_2 l2_5 l5_8
private lemma o42 (g:Ctx):T g 1 3 6→T g 3 4 6→F g 1 4 6→False:=m2T g 1 3 4 6 l1_3 l3_4 l4_6
private lemma o43 (g:Ctx):T g 1 3 4→T g 3 4 6→F g 1 3 6→False:=m3T g 1 3 4 6 l1_3 l3_4 l4_6
private lemma o44 (g:Ctx):T g 1 3 7→T g 3 5 7→F g 1 5 7→False:=m2T g 1 3 5 7 l1_3 l3_5 l5_7
private lemma o45 (g:Ctx):T g 1 3 5→T g 3 5 7→F g 1 3 7→False:=m3T g 1 3 5 7 l1_3 l3_5 l5_7
private lemma o46 (g:Ctx):T g 1 3 5→T g 3 5 9→F g 1 3 9→False:=m3T g 1 3 5 9 l1_3 l3_5 l5_9
private lemma o47 (g:Ctx):F g 1 4 9→F g 4 9 10→T g 1 4 10→False:=m3F g 1 4 9 10 l1_4 l4_9 l9_10
private lemma o48 (g:Ctx):F g 1 4 9→F g 4 9 11→T g 1 4 11→False:=m3F g 1 4 9 11 l1_4 l4_9 l9_11
private lemma o49 (g:Ctx):F g 1 9 11→F g 9 11 12→T g 1 9 12→False:=m3F g 1 9 11 12 l1_9 l9_11 l11_12
private lemma o50 (g:Ctx):F g 2 3 4→F g 2 4 5→T g 2 3 5→False:=m1F g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o51 (g:Ctx):F g 2 3 5→F g 3 4 5→T g 2 4 5→False:=m2F g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o52 (g:Ctx):T g 2 3 5→T g 3 4 5→F g 2 4 5→False:=m2T g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o53 (g:Ctx):T g 2 3 4→T g 3 4 5→F g 2 3 5→False:=m3T g 2 3 4 5 l2_3 l3_4 l4_5
private lemma o54 (g:Ctx):F g 2 3 6→F g 3 4 6→T g 2 4 6→False:=m2F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o55 (g:Ctx):T g 2 3 6→T g 3 4 6→F g 2 4 6→False:=m2T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o56 (g:Ctx):F g 2 3 4→F g 3 4 6→T g 2 3 6→False:=m3F g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o57 (g:Ctx):T g 2 3 4→T g 3 4 6→F g 2 3 6→False:=m3T g 2 3 4 6 l2_3 l3_4 l4_6
private lemma o58 (g:Ctx):T g 2 3 7→T g 3 4 7→F g 2 4 7→False:=m2T g 2 3 4 7 l2_3 l3_4 l4_7
private lemma o59 (g:Ctx):F g 2 3 4→F g 2 4 9→T g 2 3 9→False:=m1F g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o60 (g:Ctx):F g 2 3 4→F g 3 4 9→T g 2 3 9→False:=m3F g 2 3 4 9 l2_3 l3_4 l4_9
private lemma o61 (g:Ctx):F g 2 3 5→F g 2 5 6→T g 2 3 6→False:=m1F g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o62 (g:Ctx):T g 2 3 6→T g 3 5 6→F g 2 5 6→False:=m2T g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o63 (g:Ctx):T g 2 3 5→T g 3 5 6→F g 2 3 6→False:=m3T g 2 3 5 6 l2_3 l3_5 l5_6
private lemma o64 (g:Ctx):T g 2 3 5→T g 2 5 7→F g 2 3 7→False:=m1T g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o65 (g:Ctx):T g 2 3 7→T g 3 5 7→F g 2 5 7→False:=m2T g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o66 (g:Ctx):T g 2 3 5→T g 3 5 7→F g 2 3 7→False:=m3T g 2 3 5 7 l2_3 l3_5 l5_7
private lemma o67 (g:Ctx):F g 2 3 5→F g 2 5 9→T g 2 3 9→False:=m1F g 2 3 5 9 l2_3 l3_5 l5_9
private lemma o68 (g:Ctx):T g 2 3 9→T g 3 5 9→F g 2 5 9→False:=m2T g 2 3 5 9 l2_3 l3_5 l5_9
private lemma o69 (g:Ctx):T g 2 3 6→T g 3 6 7→F g 2 3 7→False:=m3T g 2 3 6 7 l2_3 l3_6 l6_7
private lemma o70 (g:Ctx):F g 2 3 6→F g 2 6 9→T g 2 3 9→False:=m1F g 2 3 6 9 l2_3 l3_6 l6_9
private lemma o71 (g:Ctx):F g 2 3 6→F g 3 6 9→T g 2 3 9→False:=m3F g 2 3 6 9 l2_3 l3_6 l6_9
private lemma o72 (g:Ctx):F g 2 3 7→F g 2 7 9→T g 2 3 9→False:=m1F g 2 3 7 9 l2_3 l3_7 l7_9
private lemma o73 (g:Ctx):T g 2 4 6→T g 4 5 6→F g 2 5 6→False:=m2T g 2 4 5 6 l2_4 l4_5 l5_6
private lemma o74 (g:Ctx):T g 2 4 5→T g 2 5 7→F g 2 4 7→False:=m1T g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o75 (g:Ctx):T g 2 4 7→T g 4 5 7→F g 2 5 7→False:=m2T g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o76 (g:Ctx):T g 2 4 5→T g 4 5 7→F g 2 4 7→False:=m3T g 2 4 5 7 l2_4 l4_5 l5_7
private lemma o77 (g:Ctx):F g 2 4 5→F g 2 5 9→T g 2 4 9→False:=m1F g 2 4 5 9 l2_4 l4_5 l5_9
private lemma o78 (g:Ctx):T g 2 4 6→T g 2 6 8→F g 2 4 8→False:=m1T g 2 4 6 8 l2_4 l4_6 l6_8
private lemma o79 (g:Ctx):F g 2 4 6→F g 2 6 9→T g 2 4 9→False:=m1F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o80 (g:Ctx):F g 2 4 6→F g 4 6 9→T g 2 4 9→False:=m3F g 2 4 6 9 l2_4 l4_6 l6_9
private lemma o81 (g:Ctx):T g 2 4 8→T g 4 7 8→F g 2 7 8→False:=m2T g 2 4 7 8 l2_4 l4_7 l7_8
private lemma o82 (g:Ctx):F g 2 4 8→F g 4 8 9→T g 2 4 9→False:=m3F g 2 4 8 9 l2_4 l4_8 l8_9
private lemma o83 (g:Ctx):F g 2 5 6→F g 2 6 8→T g 2 5 8→False:=m1F g 2 5 6 8 l2_5 l5_6 l6_8
private lemma o84 (g:Ctx):F g 2 5 6→F g 5 6 8→T g 2 5 8→False:=m3F g 2 5 6 8 l2_5 l5_6 l6_8
private lemma o85 (g:Ctx):F g 2 5 9→F g 5 6 9→T g 2 6 9→False:=m2F g 2 5 6 9 l2_5 l5_6 l6_9
private lemma o86 (g:Ctx):F g 2 5 6→F g 5 6 9→T g 2 5 9→False:=m3F g 2 5 6 9 l2_5 l5_6 l6_9
private lemma o87 (g:Ctx):F g 2 5 8→F g 5 7 8→T g 2 7 8→False:=m2F g 2 5 7 8 l2_5 l5_7 l7_8
private lemma o88 (g:Ctx):F g 2 5 7→F g 5 7 8→T g 2 5 8→False:=m3F g 2 5 7 8 l2_5 l5_7 l7_8
private lemma o89 (g:Ctx):F g 2 5 9→F g 5 7 9→T g 2 7 9→False:=m2F g 2 5 7 9 l2_5 l5_7 l7_9
private lemma o90 (g:Ctx):T g 2 7 10→T g 7 8 10→F g 2 8 10→False:=m2T g 2 7 8 10 l2_7 l7_8 l8_10
private lemma o91 (g:Ctx):T g 2 7 8→T g 7 8 10→F g 2 7 10→False:=m3T g 2 7 8 10 l2_7 l7_8 l8_10
private lemma o92 (g:Ctx):T g 2 7 13→T g 7 8 13→F g 2 8 13→False:=m2T g 2 7 8 13 l2_7 l7_8 l8_13
private lemma o93 (g:Ctx):T g 2 7 8→T g 7 8 13→F g 2 7 13→False:=m3T g 2 7 8 13 l2_7 l7_8 l8_13
private lemma o94 (g:Ctx):F g 3 4 5→F g 3 5 6→T g 3 4 6→False:=m1F g 3 4 5 6 l3_4 l4_5 l5_6
private lemma o95 (g:Ctx):F g 3 4 6→F g 4 5 6→T g 3 5 6→False:=m2F g 3 4 5 6 l3_4 l4_5 l5_6
private lemma o96 (g:Ctx):T g 3 4 6→T g 4 5 6→F g 3 5 6→False:=m2T g 3 4 5 6 l3_4 l4_5 l5_6
private lemma o97 (g:Ctx):F g 3 4 5→F g 4 5 6→T g 3 4 6→False:=m3F g 3 4 5 6 l3_4 l4_5 l5_6
private lemma o98 (g:Ctx):T g 3 4 5→T g 3 5 7→F g 3 4 7→False:=m1T g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o99 (g:Ctx):T g 3 4 7→T g 4 5 7→F g 3 5 7→False:=m2T g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o100 (g:Ctx):T g 3 4 5→T g 4 5 7→F g 3 4 7→False:=m3T g 3 4 5 7 l3_4 l4_5 l5_7
private lemma o101 (g:Ctx):F g 3 4 5→F g 3 5 8→T g 3 4 8→False:=m1F g 3 4 5 8 l3_4 l4_5 l5_8
private lemma o102 (g:Ctx):F g 3 4 8→F g 4 6 8→T g 3 6 8→False:=m2F g 3 4 6 8 l3_4 l4_6 l6_8
private lemma o103 (g:Ctx):F g 3 4 6→F g 3 6 9→T g 3 4 9→False:=m1F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o104 (g:Ctx):F g 3 4 6→F g 4 6 9→T g 3 4 9→False:=m3F g 3 4 6 9 l3_4 l4_6 l6_9
private lemma o105 (g:Ctx):F g 3 4 6→F g 4 6 11→T g 3 4 11→False:=m3F g 3 4 6 11 l3_4 l4_6 l6_11
private lemma o106 (g:Ctx):F g 3 4 11→F g 4 9 11→T g 3 9 11→False:=m2F g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o107 (g:Ctx):F g 3 4 9→F g 4 9 11→T g 3 4 11→False:=m3F g 3 4 9 11 l3_4 l4_9 l9_11
private lemma o108 (g:Ctx):F g 3 4 9→F g 4 9 12→T g 3 4 12→False:=m3F g 3 4 9 12 l3_4 l4_9 l9_12
private lemma o109 (g:Ctx):F g 3 5 6→F g 3 6 7→T g 3 5 7→False:=m1F g 3 5 6 7 l3_5 l5_6 l6_7
private lemma o110 (g:Ctx):F g 3 5 6→F g 3 6 8→T g 3 5 8→False:=m1F g 3 5 6 8 l3_5 l5_6 l6_8
private lemma o111 (g:Ctx):T g 3 5 8→T g 5 6 8→F g 3 6 8→False:=m2T g 3 5 6 8 l3_5 l5_6 l6_8
private lemma o112 (g:Ctx):F g 3 5 9→F g 5 6 9→T g 3 6 9→False:=m2F g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o113 (g:Ctx):F g 3 5 6→F g 5 6 9→T g 3 5 9→False:=m3F g 3 5 6 9 l3_5 l5_6 l6_9
private lemma o114 (g:Ctx):F g 3 5 6→F g 3 6 11→T g 3 5 11→False:=m1F g 3 5 6 11 l3_5 l5_6 l6_11
private lemma o115 (g:Ctx):T g 3 5 6→T g 5 6 11→F g 3 5 11→False:=m3T g 3 5 6 11 l3_5 l5_6 l6_11
private lemma o116 (g:Ctx):F g 3 5 8→F g 5 7 8→T g 3 7 8→False:=m2F g 3 5 7 8 l3_5 l5_7 l7_8
private lemma o117 (g:Ctx):F g 3 5 7→F g 5 7 8→T g 3 5 8→False:=m3F g 3 5 7 8 l3_5 l5_7 l7_8
private lemma o118 (g:Ctx):F g 3 5 9→F g 5 8 9→T g 3 8 9→False:=m2F g 3 5 8 9 l3_5 l5_8 l8_9
private lemma o119 (g:Ctx):F g 3 5 8→F g 5 8 11→T g 3 5 11→False:=m3F g 3 5 8 11 l3_5 l5_8 l8_11
private lemma o120 (g:Ctx):F g 3 5 11→F g 5 9 11→T g 3 9 11→False:=m2F g 3 5 9 11 l3_5 l5_9 l9_11
private lemma o121 (g:Ctx):F g 3 6 8→F g 6 7 8→T g 3 7 8→False:=m2F g 3 6 7 8 l3_6 l6_7 l7_8
private lemma o122 (g:Ctx):F g 3 6 7→F g 6 7 8→T g 3 6 8→False:=m3F g 3 6 7 8 l3_6 l6_7 l7_8
private lemma o123 (g:Ctx):T g 3 6 7→T g 6 7 10→F g 3 6 10→False:=m3T g 3 6 7 10 l3_6 l6_7 l7_10
private lemma o124 (g:Ctx):T g 3 6 13→T g 6 7 13→F g 3 7 13→False:=m2T g 3 6 7 13 l3_6 l6_7 l7_13
private lemma o125 (g:Ctx):T g 3 6 8→T g 6 8 13→F g 3 6 13→False:=m3T g 3 6 8 13 l3_6 l6_8 l8_13
private lemma o126 (g:Ctx):T g 3 6 11→T g 6 9 11→F g 3 9 11→False:=m2T g 3 6 9 11 l3_6 l6_9 l9_11
private lemma o127 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 6 11→False:=m3T g 3 6 9 11 l3_6 l6_9 l9_11
private lemma o128 (g:Ctx):F g 3 6 9→F g 3 9 12→T g 3 6 12→False:=m1F g 3 6 9 12 l3_6 l6_9 l9_12
private lemma o129 (g:Ctx):F g 3 6 11→F g 6 11 12→T g 3 6 12→False:=m3F g 3 6 11 12 l3_6 l6_11 l11_12
private lemma o130 (g:Ctx):T g 3 7 8→T g 7 8 10→F g 3 7 10→False:=m3T g 3 7 8 10 l3_7 l7_8 l8_10
private lemma o131 (g:Ctx):F g 3 7 8→F g 7 8 11→T g 3 7 11→False:=m3F g 3 7 8 11 l3_7 l7_8 l8_11
private lemma o132 (g:Ctx):F g 3 7 11→F g 7 10 11→T g 3 10 11→False:=m2F g 3 7 10 11 l3_7 l7_10 l10_11
private lemma o133 (g:Ctx):F g 3 9 12→F g 9 11 12→T g 3 11 12→False:=m2F g 3 9 11 12 l3_9 l9_11 l11_12
private lemma o134 (g:Ctx):F g 3 9 11→F g 9 11 12→T g 3 9 12→False:=m3F g 3 9 11 12 l3_9 l9_11 l11_12
private lemma o135 (g:Ctx):F g 3 9 13→F g 9 11 13→T g 3 11 13→False:=m2F g 3 9 11 13 l3_9 l9_11 l11_13
private lemma o136 (g:Ctx):F g 3 9 11→F g 9 11 13→T g 3 9 13→False:=m3F g 3 9 11 13 l3_9 l9_11 l11_13
private lemma o137 (g:Ctx):F g 3 9 14→F g 9 11 14→T g 3 11 14→False:=m2F g 3 9 11 14 l3_9 l9_11 l11_14
private lemma o138 (g:Ctx):F g 3 9 11→F g 9 11 14→T g 3 9 14→False:=m3F g 3 9 11 14 l3_9 l9_11 l11_14
private lemma o139 (g:Ctx):F g 3 9 11→F g 9 11 15→T g 3 9 15→False:=m3F g 3 9 11 15 l3_9 l9_11 l11_15
private lemma o140 (g:Ctx):F g 3 9 15→F g 9 14 15→T g 3 14 15→False:=m2F g 3 9 14 15 l3_9 l9_14 l14_15
private lemma o141 (g:Ctx):F g 3 11 12→F g 11 12 13→T g 3 11 13→False:=m3F g 3 11 12 13 l3_11 l11_12 l12_13
private lemma o142 (g:Ctx):T g 4 5 7→T g 5 6 7→F g 4 6 7→False:=m2T g 4 5 6 7 l4_5 l5_6 l6_7
private lemma o143 (g:Ctx):T g 4 5 6→T g 5 6 7→F g 4 5 7→False:=m3T g 4 5 6 7 l4_5 l5_6 l6_7
private lemma o144 (g:Ctx):F g 4 5 8→F g 5 6 8→T g 4 6 8→False:=m2F g 4 5 6 8 l4_5 l5_6 l6_8
private lemma o145 (g:Ctx):F g 4 5 6→F g 5 6 8→T g 4 5 8→False:=m3F g 4 5 6 8 l4_5 l5_6 l6_8
private lemma o146 (g:Ctx):T g 4 5 6→T g 5 6 8→F g 4 5 8→False:=m3T g 4 5 6 8 l4_5 l5_6 l6_8
private lemma o147 (g:Ctx):F g 4 5 9→F g 5 6 9→T g 4 6 9→False:=m2F g 4 5 6 9 l4_5 l5_6 l6_9
private lemma o148 (g:Ctx):F g 4 5 6→F g 5 6 9→T g 4 5 9→False:=m3F g 4 5 6 9 l4_5 l5_6 l6_9
private lemma o149 (g:Ctx):F g 4 5 6→F g 4 6 11→T g 4 5 11→False:=m1F g 4 5 6 11 l4_5 l5_6 l6_11
private lemma o150 (g:Ctx):F g 4 5 6→F g 5 6 11→T g 4 5 11→False:=m3F g 4 5 6 11 l4_5 l5_6 l6_11
private lemma o151 (g:Ctx):T g 4 5 6→T g 5 6 11→F g 4 5 11→False:=m3T g 4 5 6 11 l4_5 l5_6 l6_11
private lemma o152 (g:Ctx):F g 4 5 6→F g 4 6 12→T g 4 5 12→False:=m1F g 4 5 6 12 l4_5 l5_6 l6_12
private lemma o153 (g:Ctx):F g 4 5 9→F g 5 7 9→T g 4 7 9→False:=m2F g 4 5 7 9 l4_5 l5_7 l7_9
private lemma o154 (g:Ctx):F g 4 5 9→F g 5 8 9→T g 4 8 9→False:=m2F g 4 5 8 9 l4_5 l5_8 l8_9
private lemma o155 (g:Ctx):F g 4 5 11→F g 5 9 11→T g 4 9 11→False:=m2F g 4 5 9 11 l4_5 l5_9 l9_11
private lemma o156 (g:Ctx):F g 4 5 12→F g 5 9 12→T g 4 9 12→False:=m2F g 4 5 9 12 l4_5 l5_9 l9_12
private lemma o157 (g:Ctx):F g 4 6 9→F g 6 7 9→T g 4 7 9→False:=m2F g 4 6 7 9 l4_6 l6_7 l7_9
private lemma o158 (g:Ctx):T g 4 6 13→T g 6 7 13→F g 4 7 13→False:=m2T g 4 6 7 13 l4_6 l6_7 l7_13
private lemma o159 (g:Ctx):F g 4 6 9→F g 6 8 9→T g 4 8 9→False:=m2F g 4 6 8 9 l4_6 l6_8 l8_9
private lemma o160 (g:Ctx):F g 4 6 10→F g 6 8 10→T g 4 8 10→False:=m2F g 4 6 8 10 l4_6 l6_8 l8_10
private lemma o161 (g:Ctx):T g 4 6 8→T g 6 8 10→F g 4 6 10→False:=m3T g 4 6 8 10 l4_6 l6_8 l8_10
private lemma o162 (g:Ctx):F g 4 6 8→F g 6 8 11→T g 4 6 11→False:=m3F g 4 6 8 11 l4_6 l6_8 l8_11
private lemma o163 (g:Ctx):F g 4 6 12→F g 6 8 12→T g 4 8 12→False:=m2F g 4 6 8 12 l4_6 l6_8 l8_12
private lemma o164 (g:Ctx):T g 4 6 11→T g 6 9 11→F g 4 9 11→False:=m2T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o165 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 6 11→False:=m3T g 4 6 9 11 l4_6 l6_9 l9_11
private lemma o166 (g:Ctx):F g 4 6 12→F g 6 9 12→T g 4 9 12→False:=m2F g 4 6 9 12 l4_6 l6_9 l9_12
private lemma o167 (g:Ctx):F g 4 7 9→F g 7 8 9→T g 4 8 9→False:=m2F g 4 7 8 9 l4_7 l7_8 l8_9
private lemma o168 (g:Ctx):F g 4 8 11→F g 8 10 11→T g 4 10 11→False:=m2F g 4 8 10 11 l4_8 l8_10 l10_11
private lemma o169 (g:Ctx):T g 4 8 11→T g 8 11 13→F g 4 8 13→False:=m3T g 4 8 11 13 l4_8 l8_11 l11_13
private lemma o170 (g:Ctx):F g 4 9 11→F g 9 11 12→T g 4 9 12→False:=m3F g 4 9 11 12 l4_9 l9_11 l11_12
private lemma o171 (g:Ctx):F g 4 9 14→F g 9 11 14→T g 4 11 14→False:=m2F g 4 9 11 14 l4_9 l9_11 l11_14
private lemma o172 (g:Ctx):T g 5 6 7→T g 5 7 9→F g 5 6 9→False:=m1T g 5 6 7 9 l5_6 l6_7 l7_9
private lemma o173 (g:Ctx):T g 5 6 10→T g 6 7 10→F g 5 7 10→False:=m2T g 5 6 7 10 l5_6 l6_7 l7_10
private lemma o174 (g:Ctx):T g 5 6 12→T g 6 7 12→F g 5 7 12→False:=m2T g 5 6 7 12 l5_6 l6_7 l7_12
private lemma o175 (g:Ctx):T g 5 6 13→T g 6 7 13→F g 5 7 13→False:=m2T g 5 6 7 13 l5_6 l6_7 l7_13
private lemma o176 (g:Ctx):T g 5 6 10→T g 6 8 10→F g 5 8 10→False:=m2T g 5 6 8 10 l5_6 l6_8 l8_10
private lemma o177 (g:Ctx):T g 5 6 8→T g 6 8 10→F g 5 6 10→False:=m3T g 5 6 8 10 l5_6 l6_8 l8_10
private lemma o178 (g:Ctx):T g 5 6 12→T g 6 8 12→F g 5 8 12→False:=m2T g 5 6 8 12 l5_6 l6_8 l8_12
private lemma o179 (g:Ctx):T g 5 6 13→T g 6 8 13→F g 5 8 13→False:=m2T g 5 6 8 13 l5_6 l6_8 l8_13
private lemma o180 (g:Ctx):T g 5 6 8→T g 6 8 13→F g 5 6 13→False:=m3T g 5 6 8 13 l5_6 l6_8 l8_13
private lemma o181 (g:Ctx):T g 5 6 11→T g 6 9 11→F g 5 9 11→False:=m2T g 5 6 9 11 l5_6 l6_9 l9_11
private lemma o182 (g:Ctx):F g 5 6 10→F g 5 10 11→T g 5 6 11→False:=m1F g 5 6 10 11 l5_6 l6_10 l10_11
private lemma o183 (g:Ctx):F g 5 6 10→F g 6 10 11→T g 5 6 11→False:=m3F g 5 6 10 11 l5_6 l6_10 l10_11
private lemma o184 (g:Ctx):T g 5 6 12→T g 6 10 12→F g 5 10 12→False:=m2T g 5 6 10 12 l5_6 l6_10 l10_12
private lemma o185 (g:Ctx):T g 5 6 13→T g 6 10 13→F g 5 10 13→False:=m2T g 5 6 10 13 l5_6 l6_10 l10_13
private lemma o186 (g:Ctx):T g 5 6 13→T g 6 12 13→F g 5 12 13→False:=m2T g 5 6 12 13 l5_6 l6_12 l12_13
private lemma o187 (g:Ctx):T g 5 6 12→T g 6 12 13→F g 5 6 13→False:=m3T g 5 6 12 13 l5_6 l6_12 l12_13
private lemma o188 (g:Ctx):T g 5 6 12→T g 6 12 14→F g 5 6 14→False:=m3T g 5 6 12 14 l5_6 l6_12 l12_14
private lemma o189 (g:Ctx):T g 5 6 14→T g 6 13 14→F g 5 13 14→False:=m2T g 5 6 13 14 l5_6 l6_13 l13_14
private lemma o190 (g:Ctx):F g 5 7 11→F g 7 8 11→T g 5 8 11→False:=m2F g 5 7 8 11 l5_7 l7_8 l8_11
private lemma o191 (g:Ctx):F g 5 7 8→F g 7 8 11→T g 5 7 11→False:=m3F g 5 7 8 11 l5_7 l7_8 l8_11
private lemma o192 (g:Ctx):F g 5 7 11→F g 7 10 11→T g 5 10 11→False:=m2F g 5 7 10 11 l5_7 l7_10 l10_11
private lemma o193 (g:Ctx):T g 5 9 13→T g 9 12 13→F g 5 12 13→False:=m2T g 5 9 12 13 l5_9 l9_12 l12_13
private lemma o194 (g:Ctx):F g 5 10 13→F g 10 12 13→T g 5 12 13→False:=m2F g 5 10 12 13 l5_10 l10_12 l12_13
private lemma o195 (g:Ctx):T g 5 11 13→T g 11 12 13→F g 5 12 13→False:=m2T g 5 11 12 13 l5_11 l11_12 l12_13
private lemma o196 (g:Ctx):F g 6 7 9→F g 7 8 9→T g 6 8 9→False:=m2F g 6 7 8 9 l6_7 l7_8 l8_9
private lemma o197 (g:Ctx):F g 6 7 8→F g 7 8 9→T g 6 7 9→False:=m3F g 6 7 8 9 l6_7 l7_8 l8_9
private lemma o198 (g:Ctx):F g 6 7 8→F g 6 8 10→T g 6 7 10→False:=m1F g 6 7 8 10 l6_7 l7_8 l8_10
private lemma o199 (g:Ctx):F g 6 7 11→F g 7 8 11→T g 6 8 11→False:=m2F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o200 (g:Ctx):F g 6 7 8→F g 7 8 11→T g 6 7 11→False:=m3F g 6 7 8 11 l6_7 l7_8 l8_11
private lemma o201 (g:Ctx):F g 6 7 8→F g 6 8 13→T g 6 7 13→False:=m1F g 6 7 8 13 l6_7 l7_8 l8_13
private lemma o202 (g:Ctx):F g 6 7 11→F g 7 9 11→T g 6 9 11→False:=m2F g 6 7 9 11 l6_7 l7_9 l9_11
private lemma o203 (g:Ctx):F g 6 7 11→F g 7 10 11→T g 6 10 11→False:=m2F g 6 7 10 11 l6_7 l7_10 l10_11
private lemma o204 (g:Ctx):F g 6 8 12→F g 8 9 12→T g 6 9 12→False:=m2F g 6 8 9 12 l6_8 l8_9 l9_12
private lemma o205 (g:Ctx):F g 6 8 10→F g 6 10 13→T g 6 8 13→False:=m1F g 6 8 10 13 l6_8 l8_10 l10_13
private lemma o206 (g:Ctx):T g 6 8 10→T g 6 10 13→F g 6 8 13→False:=m1T g 6 8 10 13 l6_8 l8_10 l10_13
private lemma o207 (g:Ctx):F g 6 8 13→F g 8 10 13→T g 6 10 13→False:=m2F g 6 8 10 13 l6_8 l8_10 l10_13
private lemma o208 (g:Ctx):F g 6 8 10→F g 8 10 13→T g 6 8 13→False:=m3F g 6 8 10 13 l6_8 l8_10 l10_13
private lemma o209 (g:Ctx):T g 6 8 10→T g 8 10 13→F g 6 8 13→False:=m3T g 6 8 10 13 l6_8 l8_10 l10_13
private lemma o210 (g:Ctx):T g 6 8 13→T g 8 11 13→F g 6 11 13→False:=m2T g 6 8 11 13 l6_8 l8_11 l11_13
private lemma o211 (g:Ctx):T g 6 8 12→T g 6 12 13→F g 6 8 13→False:=m1T g 6 8 12 13 l6_8 l8_12 l12_13
private lemma o212 (g:Ctx):T g 6 8 12→T g 8 12 13→F g 6 8 13→False:=m3T g 6 8 12 13 l6_8 l8_12 l12_13
private lemma o213 (g:Ctx):T g 6 9 12→T g 9 11 12→F g 6 11 12→False:=m2T g 6 9 11 12 l6_9 l9_11 l11_12
private lemma o214 (g:Ctx):T g 6 9 13→T g 9 11 13→F g 6 11 13→False:=m2T g 6 9 11 13 l6_9 l9_11 l11_13
private lemma o215 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 9 13→False:=m3T g 6 9 11 13 l6_9 l9_11 l11_13
private lemma o216 (g:Ctx):T g 6 9 11→T g 6 11 14→F g 6 9 14→False:=m1T g 6 9 11 14 l6_9 l9_11 l11_14
private lemma o217 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 9 14→False:=m3T g 6 9 11 14 l6_9 l9_11 l11_14
private lemma o218 (g:Ctx):T g 6 9 13→T g 9 12 13→F g 6 12 13→False:=m2T g 6 9 12 13 l6_9 l9_12 l12_13
private lemma o219 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 9 13→False:=m3T g 6 9 12 13 l6_9 l9_12 l12_13
private lemma o220 (g:Ctx):F g 6 10 13→F g 10 12 13→T g 6 12 13→False:=m2F g 6 10 12 13 l6_10 l10_12 l12_13
private lemma o221 (g:Ctx):F g 6 10 12→F g 10 12 13→T g 6 10 13→False:=m3F g 6 10 12 13 l6_10 l10_12 l12_13
private lemma o222 (g:Ctx):T g 6 10 13→T g 10 13 14→F g 6 10 14→False:=m3T g 6 10 13 14 l6_10 l10_13 l13_14
private lemma o223 (g:Ctx):T g 6 11 13→T g 11 12 13→F g 6 12 13→False:=m2T g 6 11 12 13 l6_11 l11_12 l12_13
private lemma o224 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 11 13→False:=m3T g 6 11 12 13 l6_11 l11_12 l12_13
private lemma o225 (g:Ctx):F g 6 11 14→F g 11 13 14→T g 6 13 14→False:=m2F g 6 11 13 14 l6_11 l11_13 l13_14
private lemma o226 (g:Ctx):F g 6 12 14→F g 12 13 14→T g 6 13 14→False:=m2F g 6 12 13 14 l6_12 l12_13 l13_14
private lemma o227 (g:Ctx):F g 6 12 13→F g 12 13 15→T g 6 12 15→False:=m3F g 6 12 13 15 l6_12 l12_13 l13_15
private lemma o228 (g:Ctx):F g 6 12 15→F g 12 14 15→T g 6 14 15→False:=m2F g 6 12 14 15 l6_12 l12_14 l14_15
private lemma o229 (g:Ctx):T g 7 8 10→T g 7 10 11→F g 7 8 11→False:=m1T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o230 (g:Ctx):T g 7 8 10→T g 8 10 11→F g 7 8 11→False:=m3T g 7 8 10 11 l7_8 l8_10 l10_11
private lemma o231 (g:Ctx):T g 7 8 10→T g 7 10 12→F g 7 8 12→False:=m1T g 7 8 10 12 l7_8 l8_10 l10_12
private lemma o232 (g:Ctx):T g 7 8 12→T g 8 10 12→F g 7 10 12→False:=m2T g 7 8 10 12 l7_8 l8_10 l10_12
private lemma o233 (g:Ctx):T g 7 8 10→T g 8 10 12→F g 7 8 12→False:=m3T g 7 8 10 12 l7_8 l8_10 l10_12
private lemma o234 (g:Ctx):T g 7 8 10→T g 7 10 13→F g 7 8 13→False:=m1T g 7 8 10 13 l7_8 l8_10 l10_13
private lemma o235 (g:Ctx):T g 7 8 13→T g 8 10 13→F g 7 10 13→False:=m2T g 7 8 10 13 l7_8 l8_10 l10_13
private lemma o236 (g:Ctx):T g 7 8 10→T g 8 10 13→F g 7 8 13→False:=m3T g 7 8 10 13 l7_8 l8_10 l10_13
private lemma o237 (g:Ctx):F g 7 8 11→F g 7 11 13→T g 7 8 13→False:=m1F g 7 8 11 13 l7_8 l8_11 l11_13
private lemma o238 (g:Ctx):T g 7 8 12→T g 7 12 13→F g 7 8 13→False:=m1T g 7 8 12 13 l7_8 l8_12 l12_13
private lemma o239 (g:Ctx):T g 7 8 13→T g 8 12 13→F g 7 12 13→False:=m2T g 7 8 12 13 l7_8 l8_12 l12_13
private lemma o240 (g:Ctx):T g 7 8 12→T g 8 12 13→F g 7 8 13→False:=m3T g 7 8 12 13 l7_8 l8_12 l12_13
private lemma o241 (g:Ctx):F g 7 10 11→F g 7 11 13→T g 7 10 13→False:=m1F g 7 10 11 13 l7_10 l10_11 l11_13
private lemma o242 (g:Ctx):T g 7 10 12→T g 7 12 13→F g 7 10 13→False:=m1T g 7 10 12 13 l7_10 l10_12 l12_13
private lemma o243 (g:Ctx):T g 7 10 12→T g 10 12 13→F g 7 10 13→False:=m3T g 7 10 12 13 l7_10 l10_12 l12_13
private lemma o244 (g:Ctx):F g 7 10 13→F g 10 13 14→T g 7 10 14→False:=m3F g 7 10 13 14 l7_10 l10_13 l13_14
private lemma o245 (g:Ctx):T g 8 9 11→T g 9 10 11→F g 8 10 11→False:=m2T g 8 9 10 11 l8_9 l9_10 l10_11
private lemma o246 (g:Ctx):T g 8 9 10→T g 8 10 13→F g 8 9 13→False:=m1T g 8 9 10 13 l8_9 l9_10 l10_13
private lemma o247 (g:Ctx):T g 8 9 11→T g 9 11 12→F g 8 9 12→False:=m3T g 8 9 11 12 l8_9 l9_11 l11_12
private lemma o248 (g:Ctx):F g 8 9 13→F g 9 12 13→T g 8 12 13→False:=m2F g 8 9 12 13 l8_9 l9_12 l12_13
private lemma o249 (g:Ctx):T g 8 9 13→T g 9 12 13→F g 8 12 13→False:=m2T g 8 9 12 13 l8_9 l9_12 l12_13
private lemma o250 (g:Ctx):T g 8 9 12→T g 9 12 13→F g 8 9 13→False:=m3T g 8 9 12 13 l8_9 l9_12 l12_13
private lemma o251 (g:Ctx):T g 8 10 11→T g 8 11 12→F g 8 10 12→False:=m1T g 8 10 11 12 l8_10 l10_11 l11_12
private lemma o252 (g:Ctx):F g 8 10 12→F g 10 11 12→T g 8 11 12→False:=m2F g 8 10 11 12 l8_10 l10_11 l11_12
private lemma o253 (g:Ctx):F g 8 10 15→F g 10 11 15→T g 8 11 15→False:=m2F g 8 10 11 15 l8_10 l10_11 l11_15
private lemma o254 (g:Ctx):T g 8 10 12→T g 8 12 13→F g 8 10 13→False:=m1T g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o255 (g:Ctx):T g 8 10 13→T g 10 12 13→F g 8 12 13→False:=m2T g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o256 (g:Ctx):T g 8 10 12→T g 10 12 13→F g 8 10 13→False:=m3T g 8 10 12 13 l8_10 l10_12 l12_13
private lemma o257 (g:Ctx):T g 8 11 12→T g 8 12 13→F g 8 11 13→False:=m1T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o258 (g:Ctx):T g 8 11 13→T g 11 12 13→F g 8 12 13→False:=m2T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o259 (g:Ctx):T g 8 11 12→T g 11 12 13→F g 8 11 13→False:=m3T g 8 11 12 13 l8_11 l11_12 l12_13
private lemma o260 (g:Ctx):T g 8 11 14→T g 11 13 14→F g 8 13 14→False:=m2T g 8 11 13 14 l8_11 l11_13 l13_14
private lemma o261 (g:Ctx):T g 9 10 13→T g 10 11 13→F g 9 11 13→False:=m2T g 9 10 11 13 l9_10 l10_11 l11_13
private lemma o262 (g:Ctx):F g 9 10 11→F g 9 11 14→T g 9 10 14→False:=m1F g 9 10 11 14 l9_10 l10_11 l11_14
private lemma o263 (g:Ctx):F g 9 10 13→F g 10 12 13→T g 9 12 13→False:=m2F g 9 10 12 13 l9_10 l10_12 l12_13
private lemma o264 (g:Ctx):F g 9 10 14→F g 10 13 14→T g 9 13 14→False:=m2F g 9 10 13 14 l9_10 l10_13 l13_14
private lemma o265 (g:Ctx):F g 9 11 12→F g 9 12 13→T g 9 11 13→False:=m1F g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o266 (g:Ctx):F g 9 11 13→F g 11 12 13→T g 9 12 13→False:=m2F g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o267 (g:Ctx):T g 9 11 13→T g 11 12 13→F g 9 12 13→False:=m2T g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o268 (g:Ctx):F g 9 11 12→F g 11 12 13→T g 9 11 13→False:=m3F g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o269 (g:Ctx):T g 9 11 12→T g 11 12 13→F g 9 11 13→False:=m3T g 9 11 12 13 l9_11 l11_12 l12_13
private lemma o270 (g:Ctx):F g 9 11 15→F g 11 12 15→T g 9 12 15→False:=m2F g 9 11 12 15 l9_11 l11_12 l12_15
private lemma o271 (g:Ctx):F g 9 11 12→F g 11 12 15→T g 9 11 15→False:=m3F g 9 11 12 15 l9_11 l11_12 l12_15
private lemma o272 (g:Ctx):F g 9 11 13→F g 9 13 14→T g 9 11 14→False:=m1F g 9 11 13 14 l9_11 l11_13 l13_14
private lemma o273 (g:Ctx):F g 9 11 14→F g 11 13 14→T g 9 13 14→False:=m2F g 9 11 13 14 l9_11 l11_13 l13_14
private lemma o274 (g:Ctx):F g 9 11 13→F g 11 13 14→T g 9 11 14→False:=m3F g 9 11 13 14 l9_11 l11_13 l13_14
private lemma o275 (g:Ctx):F g 9 12 13→F g 9 13 14→T g 9 12 14→False:=m1F g 9 12 13 14 l9_12 l12_13 l13_14
private lemma o276 (g:Ctx):F g 9 12 13→F g 12 13 15→T g 9 12 15→False:=m3F g 9 12 13 15 l9_12 l12_13 l13_15
private lemma o277 (g:Ctx):F g 9 12 15→F g 12 14 15→T g 9 14 15→False:=m2F g 9 12 14 15 l9_12 l12_14 l14_15
private lemma o278 (g:Ctx):T g 10 11 13→T g 11 12 13→F g 10 12 13→False:=m2T g 10 11 12 13 l10_11 l11_12 l12_13
private lemma o279 (g:Ctx):T g 10 11 14→T g 11 13 14→F g 10 13 14→False:=m2T g 10 11 13 14 l10_11 l11_13 l13_14
private lemma o280 (g:Ctx):T g 10 11 15→T g 11 13 15→F g 10 13 15→False:=m2T g 10 11 13 15 l10_11 l11_13 l13_15
private lemma o281 (g:Ctx):T g 10 11 15→T g 11 14 15→F g 10 14 15→False:=m2T g 10 11 14 15 l10_11 l11_14 l14_15
private lemma o282 (g:Ctx):F g 10 12 14→F g 12 13 14→T g 10 13 14→False:=m2F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o283 (g:Ctx):F g 10 12 13→F g 12 13 14→T g 10 12 14→False:=m3F g 10 12 13 14 l10_12 l12_13 l13_14
private lemma o284 (g:Ctx):T g 10 13 15→T g 13 14 15→F g 10 14 15→False:=m2T g 10 13 14 15 l10_13 l13_14 l14_15
private lemma o285 (g:Ctx):T g 10 13 14→T g 13 14 15→F g 10 13 15→False:=m3T g 10 13 14 15 l10_13 l13_14 l14_15
private lemma o286 (g:Ctx):F g 11 12 14→F g 12 13 14→T g 11 13 14→False:=m2F g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o287 (g:Ctx):F g 11 12 13→F g 12 13 14→T g 11 12 14→False:=m3F g 11 12 13 14 l11_12 l12_13 l13_14
private lemma o288 (g:Ctx):F g 11 12 15→F g 12 14 15→T g 11 14 15→False:=m2F g 11 12 14 15 l11_12 l12_14 l14_15
private lemma o289 (g:Ctx):F g 11 13 15→F g 13 14 15→T g 11 14 15→False:=m2F g 11 13 14 15 l11_13 l13_14 l14_15
private lemma o290 (g:Ctx):T g 11 13 15→T g 13 14 15→F g 11 14 15→False:=m2T g 11 13 14 15 l11_13 l13_14 l14_15
private lemma o291 (g:Ctx):T g 11 13 14→T g 13 14 15→F g 11 13 15→False:=m3T g 11 13 14 15 l11_13 l13_14 l14_15
private lemma o292 (g:Ctx):F g 12 13 15→F g 13 14 15→T g 12 14 15→False:=m2F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o293 (g:Ctx):F g 12 13 14→F g 13 14 15→T g 12 13 15→False:=m3F g 12 13 14 15 l12_13 l13_14 l14_15
private lemma o294 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 5→False:=k5 g 0 1 2 4 5 l0_1 l1_2 l2_4 l4_5
private lemma o295 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 7→False:=k5 g 0 1 2 4 7 l0_1 l1_2 l2_4 l4_7
private lemma o296 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 8→False:=k5 g 0 1 2 4 8 l0_1 l1_2 l2_4 l4_8
private lemma o297 (g:Ctx):T g 0 1 2→T g 1 2 4→T g 2 4 10→False:=k5 g 0 1 2 4 10 l0_1 l1_2 l2_4 l4_10
private lemma o298 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 7→False:=k5 g 0 1 2 5 7 l0_1 l1_2 l2_5 l5_7
private lemma o299 (g:Ctx):T g 0 1 2→T g 1 2 5→T g 2 5 10→False:=k5 g 0 1 2 5 10 l0_1 l1_2 l2_5 l5_10
private lemma o300 (g:Ctx):T g 0 1 2→T g 1 2 7→T g 2 7 8→False:=k5 g 0 1 2 7 8 l0_1 l1_2 l2_7 l7_8
private lemma o301 (g:Ctx):T g 0 1 2→T g 1 2 7→T g 2 7 10→False:=k5 g 0 1 2 7 10 l0_1 l1_2 l2_7 l7_10
private lemma o302 (g:Ctx):T g 0 1 2→T g 1 2 8→T g 2 8 10→False:=k5 g 0 1 2 8 10 l0_1 l1_2 l2_8 l8_10
private lemma o303 (g:Ctx):T g 0 1 2→T g 1 2 8→T g 2 8 13→False:=k5 g 0 1 2 8 13 l0_1 l1_2 l2_8 l8_13
private lemma o304 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 5→False:=k5 g 0 1 3 4 5 l0_1 l1_3 l3_4 l4_5
private lemma o305 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 6→False:=k5 g 0 1 3 4 6 l0_1 l1_3 l3_4 l4_6
private lemma o306 (g:Ctx):T g 0 1 3→T g 1 3 4→T g 3 4 7→False:=k5 g 0 1 3 4 7 l0_1 l1_3 l3_4 l4_7
private lemma o307 (g:Ctx):T g 0 1 3→T g 1 3 5→T g 3 5 7→False:=k5 g 0 1 3 5 7 l0_1 l1_3 l3_5 l5_7
private lemma o308 (g:Ctx):T g 0 1 3→T g 1 3 6→T g 3 6 7→False:=k5 g 0 1 3 6 7 l0_1 l1_3 l3_6 l6_7
private lemma o309 (g:Ctx):T g 0 1 3→T g 1 3 6→T g 3 6 8→False:=k5 g 0 1 3 6 8 l0_1 l1_3 l3_6 l6_8
private lemma o310 (g:Ctx):T g 0 1 4→T g 1 4 5→T g 4 5 7→False:=k5 g 0 1 4 5 7 l0_1 l1_4 l4_5 l5_7
private lemma o311 (g:Ctx):T g 0 1 4→T g 1 4 8→T g 4 8 10→False:=k5 g 0 1 4 8 10 l0_1 l1_4 l4_8 l8_10
private lemma o312 (g:Ctx):T g 0 1 5→T g 1 5 6→T g 5 6 7→False:=k5 g 0 1 5 6 7 l0_1 l1_5 l5_6 l6_7
private lemma o313 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 5→False:=k5 g 0 2 3 4 5 l0_2 l2_3 l3_4 l4_5
private lemma o314 (g:Ctx):T g 0 2 3→T g 2 3 4→T g 3 4 6→False:=k5 g 0 2 3 4 6 l0_2 l2_3 l3_4 l4_6
private lemma o315 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 7→False:=k5 g 0 2 3 5 7 l0_2 l2_3 l3_5 l5_7
private lemma o316 (g:Ctx):T g 0 2 3→T g 2 3 5→T g 3 5 8→False:=k5 g 0 2 3 5 8 l0_2 l2_3 l3_5 l5_8
private lemma o317 (g:Ctx):T g 0 2 3→T g 2 3 6→T g 3 6 7→False:=k5 g 0 2 3 6 7 l0_2 l2_3 l3_6 l6_7
private lemma o318 (g:Ctx):T g 0 2 3→T g 2 3 7→T g 3 7 13→False:=k5 g 0 2 3 7 13 l0_2 l2_3 l3_7 l7_13
private lemma o319 (g:Ctx):T g 0 2 3→T g 2 3 8→T g 3 8 10→False:=k5 g 0 2 3 8 10 l0_2 l2_3 l3_8 l8_10
private lemma o320 (g:Ctx):T g 0 2 4→T g 2 4 5→T g 4 5 7→False:=k5 g 0 2 4 5 7 l0_2 l2_4 l4_5 l5_7
private lemma o321 (g:Ctx):T g 0 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 0 2 4 6 7 l0_2 l2_4 l4_6 l6_7
private lemma o322 (g:Ctx):T g 0 2 4→T g 2 4 7→T g 4 7 10→False:=k5 g 0 2 4 7 10 l0_2 l2_4 l4_7 l7_10
private lemma o323 (g:Ctx):T g 0 2 4→T g 2 4 8→T g 4 8 10→False:=k5 g 0 2 4 8 10 l0_2 l2_4 l4_8 l8_10
private lemma o324 (g:Ctx):T g 0 2 5→T g 2 5 7→T g 5 7 10→False:=k5 g 0 2 5 7 10 l0_2 l2_5 l5_7 l7_10
private lemma o325 (g:Ctx):T g 0 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 0 2 5 8 10 l0_2 l2_5 l5_8 l8_10
private lemma o326 (g:Ctx):T g 0 2 7→T g 2 7 8→T g 7 8 10→False:=k5 g 0 2 7 8 10 l0_2 l2_7 l7_8 l8_10
private lemma o327 (g:Ctx):T g 0 3 4→T g 3 4 5→T g 4 5 7→False:=k5 g 0 3 4 5 7 l0_3 l3_4 l4_5 l5_7
private lemma o328 (g:Ctx):T g 0 3 4→T g 3 4 5→T g 4 5 10→False:=k5 g 0 3 4 5 10 l0_3 l3_4 l4_5 l5_10
private lemma o329 (g:Ctx):T g 0 3 4→T g 3 4 8→T g 4 8 10→False:=k5 g 0 3 4 8 10 l0_3 l3_4 l4_8 l8_10
private lemma o330 (g:Ctx):T g 0 4 5→T g 4 5 6→T g 5 6 7→False:=k5 g 0 4 5 6 7 l0_4 l4_5 l5_6 l6_7
private lemma o331 (g:Ctx):T g 0 4 5→T g 4 5 7→T g 5 7 10→False:=k5 g 0 4 5 7 10 l0_4 l4_5 l5_7 l7_10
private lemma o332 (g:Ctx):T g 0 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 0 4 5 8 10 l0_4 l4_5 l5_8 l8_10
private lemma o333 (g:Ctx):T g 0 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 0 4 7 8 10 l0_4 l4_7 l7_8 l8_10
private lemma o334 (g:Ctx):T g 0 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 0 7 8 10 12 l0_7 l7_8 l8_10 l10_12
private lemma o335 (g:Ctx):T g 0 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 0 7 8 10 13 l0_7 l7_8 l8_10 l10_13
private lemma o336 (g:Ctx):T g 1 2 4→T g 2 4 5→T g 4 5 7→False:=k5 g 1 2 4 5 7 l1_2 l2_4 l4_5 l5_7
private lemma o337 (g:Ctx):T g 1 2 4→T g 2 4 6→T g 4 6 7→False:=k5 g 1 2 4 6 7 l1_2 l2_4 l4_6 l6_7
private lemma o338 (g:Ctx):T g 1 2 4→T g 2 4 8→T g 4 8 10→False:=k5 g 1 2 4 8 10 l1_2 l2_4 l4_8 l8_10
private lemma o339 (g:Ctx):T g 1 2 5→T g 2 5 7→T g 5 7 10→False:=k5 g 1 2 5 7 10 l1_2 l2_5 l5_7 l7_10
private lemma o340 (g:Ctx):T g 1 2 5→T g 2 5 7→T g 5 7 12→False:=k5 g 1 2 5 7 12 l1_2 l2_5 l5_7 l7_12
private lemma o341 (g:Ctx):T g 1 2 5→T g 2 5 7→T g 5 7 13→False:=k5 g 1 2 5 7 13 l1_2 l2_5 l5_7 l7_13
private lemma o342 (g:Ctx):T g 1 2 5→T g 2 5 8→T g 5 8 10→False:=k5 g 1 2 5 8 10 l1_2 l2_5 l5_8 l8_10
private lemma o343 (g:Ctx):T g 1 2 5→T g 2 5 10→T g 5 10 13→False:=k5 g 1 2 5 10 13 l1_2 l2_5 l5_10 l10_13
private lemma o344 (g:Ctx):T g 1 2 6→T g 2 6 7→T g 6 7 10→False:=k5 g 1 2 6 7 10 l1_2 l2_6 l6_7 l7_10
private lemma o345 (g:Ctx):T g 1 2 6→T g 2 6 8→T g 6 8 10→False:=k5 g 1 2 6 8 10 l1_2 l2_6 l6_8 l8_10
private lemma o346 (g:Ctx):T g 1 2 6→T g 2 6 8→T g 6 8 12→False:=k5 g 1 2 6 8 12 l1_2 l2_6 l6_8 l8_12
private lemma o347 (g:Ctx):T g 1 2 6→T g 2 6 8→T g 6 8 13→False:=k5 g 1 2 6 8 13 l1_2 l2_6 l6_8 l8_13
private lemma o348 (g:Ctx):T g 1 2 7→T g 2 7 8→T g 7 8 10→False:=k5 g 1 2 7 8 10 l1_2 l2_7 l7_8 l8_10
private lemma o349 (g:Ctx):T g 1 2 8→T g 2 8 10→T g 8 10 13→False:=k5 g 1 2 8 10 13 l1_2 l2_8 l8_10 l10_13
private lemma o350 (g:Ctx):T g 1 3 4→T g 3 4 5→T g 4 5 7→False:=k5 g 1 3 4 5 7 l1_3 l3_4 l4_5 l5_7
private lemma o351 (g:Ctx):T g 1 3 4→T g 3 4 5→T g 4 5 11→False:=k5 g 1 3 4 5 11 l1_3 l3_4 l4_5 l5_11
private lemma o352 (g:Ctx):T g 1 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 1 3 4 6 7 l1_3 l3_4 l4_6 l6_7
private lemma o353 (g:Ctx):T g 1 3 5→T g 3 5 6→T g 5 6 7→False:=k5 g 1 3 5 6 7 l1_3 l3_5 l5_6 l6_7
private lemma o354 (g:Ctx):T g 1 3 5→T g 3 5 7→T g 5 7 10→False:=k5 g 1 3 5 7 10 l1_3 l3_5 l5_7 l7_10
private lemma o355 (g:Ctx):T g 1 3 5→T g 3 5 7→T g 5 7 13→False:=k5 g 1 3 5 7 13 l1_3 l3_5 l5_7 l7_13
private lemma o356 (g:Ctx):T g 1 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 1 3 5 8 10 l1_3 l3_5 l5_8 l8_10
private lemma o357 (g:Ctx):T g 1 3 5→T g 3 5 8→T g 5 8 13→False:=k5 g 1 3 5 8 13 l1_3 l3_5 l5_8 l8_13
private lemma o358 (g:Ctx):T g 1 3 5→T g 3 5 9→T g 5 9 10→False:=k5 g 1 3 5 9 10 l1_3 l3_5 l5_9 l9_10
private lemma o359 (g:Ctx):T g 1 3 5→T g 3 5 10→T g 5 10 13→False:=k5 g 1 3 5 10 13 l1_3 l3_5 l5_10 l10_13
private lemma o360 (g:Ctx):T g 1 3 6→T g 3 6 8→T g 6 8 10→False:=k5 g 1 3 6 8 10 l1_3 l3_6 l6_8 l8_10
private lemma o361 (g:Ctx):T g 1 3 6→T g 3 6 8→T g 6 8 12→False:=k5 g 1 3 6 8 12 l1_3 l3_6 l6_8 l8_12
private lemma o362 (g:Ctx):T g 1 3 6→T g 3 6 8→T g 6 8 13→False:=k5 g 1 3 6 8 13 l1_3 l3_6 l6_8 l8_13
private lemma o363 (g:Ctx):T g 1 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 1 3 7 8 10 l1_3 l3_7 l7_8 l8_10
private lemma o364 (g:Ctx):T g 1 3 7→T g 3 7 10→T g 7 10 13→False:=k5 g 1 3 7 10 13 l1_3 l3_7 l7_10 l10_13
private lemma o365 (g:Ctx):T g 1 3 9→T g 3 9 11→T g 9 11 13→False:=k5 g 1 3 9 11 13 l1_3 l3_9 l9_11 l11_13
private lemma o366 (g:Ctx):T g 1 4 5→T g 4 5 6→T g 5 6 7→False:=k5 g 1 4 5 6 7 l1_4 l4_5 l5_6 l6_7
private lemma o367 (g:Ctx):T g 1 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 1 4 5 8 10 l1_4 l4_5 l5_8 l8_10
private lemma o368 (g:Ctx):T g 1 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 1 4 7 8 10 l1_4 l4_7 l7_8 l8_10
private lemma o369 (g:Ctx):T g 1 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 1 7 8 10 13 l1_7 l7_8 l8_10 l10_13
private lemma o370 (g:Ctx):T g 1 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 1 7 8 13 14 l1_7 l7_8 l8_13 l13_14
private lemma o371 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 7→False:=k5 g 2 3 4 5 7 l2_3 l3_4 l4_5 l5_7
private lemma o372 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 8→False:=k5 g 2 3 4 5 8 l2_3 l3_4 l4_5 l5_8
private lemma o373 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 4 5 10→False:=k5 g 2 3 4 5 10 l2_3 l3_4 l4_5 l5_10
private lemma o374 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 7→False:=k5 g 2 3 4 6 7 l2_3 l3_4 l4_6 l6_7
private lemma o375 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 8→False:=k5 g 2 3 4 6 8 l2_3 l3_4 l4_6 l6_8
private lemma o376 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 10→False:=k5 g 2 3 4 6 10 l2_3 l3_4 l4_6 l6_10
private lemma o377 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 12→False:=k5 g 2 3 4 6 12 l2_3 l3_4 l4_6 l6_12
private lemma o378 (g:Ctx):T g 2 3 4→T g 3 4 6→T g 4 6 13→False:=k5 g 2 3 4 6 13 l2_3 l3_4 l4_6 l6_13
private lemma o379 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 10→False:=k5 g 2 3 4 7 10 l2_3 l3_4 l4_7 l7_10
private lemma o380 (g:Ctx):T g 2 3 4→T g 3 4 7→T g 4 7 13→False:=k5 g 2 3 4 7 13 l2_3 l3_4 l4_7 l7_13
private lemma o381 (g:Ctx):T g 2 3 4→T g 3 4 8→T g 4 8 10→False:=k5 g 2 3 4 8 10 l2_3 l3_4 l4_8 l8_10
private lemma o382 (g:Ctx):T g 2 3 4→T g 3 4 11→T g 4 11 12→False:=k5 g 2 3 4 11 12 l2_3 l3_4 l4_11 l11_12
private lemma o383 (g:Ctx):T g 2 3 5→T g 3 5 6→T g 5 6 7→False:=k5 g 2 3 5 6 7 l2_3 l3_5 l5_6 l6_7
private lemma o384 (g:Ctx):T g 2 3 5→T g 3 5 7→T g 5 7 10→False:=k5 g 2 3 5 7 10 l2_3 l3_5 l5_7 l7_10
private lemma o385 (g:Ctx):T g 2 3 5→T g 3 5 7→T g 5 7 11→False:=k5 g 2 3 5 7 11 l2_3 l3_5 l5_7 l7_11
private lemma o386 (g:Ctx):T g 2 3 5→T g 3 5 7→T g 5 7 12→False:=k5 g 2 3 5 7 12 l2_3 l3_5 l5_7 l7_12
private lemma o387 (g:Ctx):T g 2 3 5→T g 3 5 7→T g 5 7 13→False:=k5 g 2 3 5 7 13 l2_3 l3_5 l5_7 l7_13
private lemma o388 (g:Ctx):T g 2 3 5→T g 3 5 8→T g 5 8 10→False:=k5 g 2 3 5 8 10 l2_3 l3_5 l5_8 l8_10
private lemma o389 (g:Ctx):T g 2 3 5→T g 3 5 8→T g 5 8 12→False:=k5 g 2 3 5 8 12 l2_3 l3_5 l5_8 l8_12
private lemma o390 (g:Ctx):T g 2 3 5→T g 3 5 8→T g 5 8 13→False:=k5 g 2 3 5 8 13 l2_3 l3_5 l5_8 l8_13
private lemma o391 (g:Ctx):T g 2 3 5→T g 3 5 10→T g 5 10 12→False:=k5 g 2 3 5 10 12 l2_3 l3_5 l5_10 l10_12
private lemma o392 (g:Ctx):T g 2 3 5→T g 3 5 10→T g 5 10 13→False:=k5 g 2 3 5 10 13 l2_3 l3_5 l5_10 l10_13
private lemma o393 (g:Ctx):T g 2 3 5→T g 3 5 11→T g 5 11 13→False:=k5 g 2 3 5 11 13 l2_3 l3_5 l5_11 l11_13
private lemma o394 (g:Ctx):T g 2 3 6→T g 3 6 7→T g 6 7 10→False:=k5 g 2 3 6 7 10 l2_3 l3_6 l6_7 l7_10
private lemma o395 (g:Ctx):T g 2 3 6→T g 3 6 8→T g 6 8 10→False:=k5 g 2 3 6 8 10 l2_3 l3_6 l6_8 l8_10
private lemma o396 (g:Ctx):T g 2 3 6→T g 3 6 8→T g 6 8 12→False:=k5 g 2 3 6 8 12 l2_3 l3_6 l6_8 l8_12
private lemma o397 (g:Ctx):T g 2 3 6→T g 3 6 8→T g 6 8 13→False:=k5 g 2 3 6 8 13 l2_3 l3_6 l6_8 l8_13
private lemma o398 (g:Ctx):T g 2 3 6→T g 3 6 10→T g 6 10 12→False:=k5 g 2 3 6 10 12 l2_3 l3_6 l6_10 l10_12
private lemma o399 (g:Ctx):T g 2 3 6→T g 3 6 11→T g 6 11 13→False:=k5 g 2 3 6 11 13 l2_3 l3_6 l6_11 l11_13
private lemma o400 (g:Ctx):T g 2 3 6→T g 3 6 12→T g 6 12 13→False:=k5 g 2 3 6 12 13 l2_3 l3_6 l6_12 l12_13
private lemma o401 (g:Ctx):T g 2 3 7→T g 3 7 8→T g 7 8 10→False:=k5 g 2 3 7 8 10 l2_3 l3_7 l7_8 l8_10
private lemma o402 (g:Ctx):T g 2 3 8→T g 3 8 10→T g 8 10 13→False:=k5 g 2 3 8 10 13 l2_3 l3_8 l8_10 l10_13
private lemma o403 (g:Ctx):T g 2 3 9→T g 3 9 10→T g 9 10 12→False:=k5 g 2 3 9 10 12 l2_3 l3_9 l9_10 l10_12
private lemma o404 (g:Ctx):T g 2 3 9→T g 3 9 11→T g 9 11 12→False:=k5 g 2 3 9 11 12 l2_3 l3_9 l9_11 l11_12
private lemma o405 (g:Ctx):T g 2 3 9→T g 3 9 11→T g 9 11 13→False:=k5 g 2 3 9 11 13 l2_3 l3_9 l9_11 l11_13
private lemma o406 (g:Ctx):T g 2 3 9→T g 3 9 12→T g 9 12 13→False:=k5 g 2 3 9 12 13 l2_3 l3_9 l9_12 l12_13
private lemma o407 (g:Ctx):T g 2 3 11→T g 3 11 12→T g 11 12 13→False:=k5 g 2 3 11 12 13 l2_3 l3_11 l11_12 l12_13
private lemma o408 (g:Ctx):T g 2 4 5→T g 4 5 6→T g 5 6 7→False:=k5 g 2 4 5 6 7 l2_4 l4_5 l5_6 l6_7
private lemma o409 (g:Ctx):T g 2 4 5→T g 4 5 7→T g 5 7 10→False:=k5 g 2 4 5 7 10 l2_4 l4_5 l5_7 l7_10
private lemma o410 (g:Ctx):T g 2 4 5→T g 4 5 7→T g 5 7 11→False:=k5 g 2 4 5 7 11 l2_4 l4_5 l5_7 l7_11
private lemma o411 (g:Ctx):T g 2 4 5→T g 4 5 7→T g 5 7 12→False:=k5 g 2 4 5 7 12 l2_4 l4_5 l5_7 l7_12
private lemma o412 (g:Ctx):T g 2 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 2 4 5 8 10 l2_4 l4_5 l5_8 l8_10
private lemma o413 (g:Ctx):T g 2 4 5→T g 4 5 8→T g 5 8 13→False:=k5 g 2 4 5 8 13 l2_4 l4_5 l5_8 l8_13
private lemma o414 (g:Ctx):T g 2 4 5→T g 4 5 10→T g 5 10 12→False:=k5 g 2 4 5 10 12 l2_4 l4_5 l5_10 l10_12
private lemma o415 (g:Ctx):T g 2 4 5→T g 4 5 10→T g 5 10 13→False:=k5 g 2 4 5 10 13 l2_4 l4_5 l5_10 l10_13
private lemma o416 (g:Ctx):T g 2 4 5→T g 4 5 11→T g 5 11 12→False:=k5 g 2 4 5 11 12 l2_4 l4_5 l5_11 l11_12
private lemma o417 (g:Ctx):T g 2 4 5→T g 4 5 11→T g 5 11 13→False:=k5 g 2 4 5 11 13 l2_4 l4_5 l5_11 l11_13
private lemma o418 (g:Ctx):T g 2 4 5→T g 4 5 12→T g 5 12 13→False:=k5 g 2 4 5 12 13 l2_4 l4_5 l5_12 l12_13
private lemma o419 (g:Ctx):T g 2 4 5→T g 4 5 13→T g 5 13 14→False:=k5 g 2 4 5 13 14 l2_4 l4_5 l5_13 l13_14
private lemma o420 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 2 4 6 7 10 l2_4 l4_6 l6_7 l7_10
private lemma o421 (g:Ctx):T g 2 4 6→T g 4 6 7→T g 6 7 13→False:=k5 g 2 4 6 7 13 l2_4 l4_6 l6_7 l7_13
private lemma o422 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 2 4 6 8 10 l2_4 l4_6 l6_8 l8_10
private lemma o423 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 12→False:=k5 g 2 4 6 8 12 l2_4 l4_6 l6_8 l8_12
private lemma o424 (g:Ctx):T g 2 4 6→T g 4 6 8→T g 6 8 13→False:=k5 g 2 4 6 8 13 l2_4 l4_6 l6_8 l8_13
private lemma o425 (g:Ctx):T g 2 4 6→T g 4 6 9→T g 6 9 11→False:=k5 g 2 4 6 9 11 l2_4 l4_6 l6_9 l9_11
private lemma o426 (g:Ctx):T g 2 4 6→T g 4 6 12→T g 6 12 13→False:=k5 g 2 4 6 12 13 l2_4 l4_6 l6_12 l12_13
private lemma o427 (g:Ctx):T g 2 4 6→T g 4 6 13→T g 6 13 14→False:=k5 g 2 4 6 13 14 l2_4 l4_6 l6_13 l13_14
private lemma o428 (g:Ctx):T g 2 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 2 4 7 8 10 l2_4 l4_7 l7_8 l8_10
private lemma o429 (g:Ctx):T g 2 4 7→T g 4 7 12→T g 7 12 13→False:=k5 g 2 4 7 12 13 l2_4 l4_7 l7_12 l12_13
private lemma o430 (g:Ctx):T g 2 4 7→T g 4 7 13→T g 7 13 14→False:=k5 g 2 4 7 13 14 l2_4 l4_7 l7_13 l13_14
private lemma o431 (g:Ctx):T g 2 4 8→T g 4 8 10→T g 8 10 13→False:=k5 g 2 4 8 10 13 l2_4 l4_8 l8_10 l10_13
private lemma o432 (g:Ctx):T g 2 4 9→T g 4 9 11→T g 9 11 12→False:=k5 g 2 4 9 11 12 l2_4 l4_9 l9_11 l11_12
private lemma o433 (g:Ctx):T g 2 4 9→T g 4 9 11→T g 9 11 13→False:=k5 g 2 4 9 11 13 l2_4 l4_9 l9_11 l11_13
private lemma o434 (g:Ctx):T g 2 4 9→T g 4 9 12→T g 9 12 13→False:=k5 g 2 4 9 12 13 l2_4 l4_9 l9_12 l12_13
private lemma o435 (g:Ctx):T g 2 5 7→T g 5 7 10→T g 7 10 12→False:=k5 g 2 5 7 10 12 l2_5 l5_7 l7_10 l10_12
private lemma o436 (g:Ctx):T g 2 5 7→T g 5 7 12→T g 7 12 13→False:=k5 g 2 5 7 12 13 l2_5 l5_7 l7_12 l12_13
private lemma o437 (g:Ctx):T g 2 5 7→T g 5 7 13→T g 7 13 14→False:=k5 g 2 5 7 13 14 l2_5 l5_7 l7_13 l13_14
private lemma o438 (g:Ctx):T g 2 5 8→T g 5 8 10→T g 8 10 12→False:=k5 g 2 5 8 10 12 l2_5 l5_8 l8_10 l10_12
private lemma o439 (g:Ctx):T g 2 5 8→T g 5 8 10→T g 8 10 13→False:=k5 g 2 5 8 10 13 l2_5 l5_8 l8_10 l10_13
private lemma o440 (g:Ctx):T g 2 5 8→T g 5 8 12→T g 8 12 13→False:=k5 g 2 5 8 12 13 l2_5 l5_8 l8_12 l12_13
private lemma o441 (g:Ctx):T g 2 5 8→T g 5 8 13→T g 8 13 14→False:=k5 g 2 5 8 13 14 l2_5 l5_8 l8_13 l13_14
private lemma o442 (g:Ctx):T g 2 5 10→T g 5 10 12→T g 10 12 13→False:=k5 g 2 5 10 12 13 l2_5 l5_10 l10_12 l12_13
private lemma o443 (g:Ctx):T g 2 6 8→T g 6 8 10→T g 8 10 13→False:=k5 g 2 6 8 10 13 l2_6 l6_8 l8_10 l10_13
private lemma o444 (g:Ctx):T g 2 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 2 6 8 12 13 l2_6 l6_8 l8_12 l12_13
private lemma o445 (g:Ctx):T g 2 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 2 6 9 11 12 l2_6 l6_9 l9_11 l11_12
private lemma o446 (g:Ctx):T g 2 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 2 7 8 10 12 l2_7 l7_8 l8_10 l10_12
private lemma o447 (g:Ctx):T g 2 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 2 7 8 10 13 l2_7 l7_8 l8_10 l10_13
private lemma o448 (g:Ctx):T g 2 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 2 7 8 12 13 l2_7 l7_8 l8_12 l12_13
private lemma o449 (g:Ctx):T g 2 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 2 7 8 13 14 l2_7 l7_8 l8_13 l13_14
private lemma o450 (g:Ctx):T g 2 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 2 7 10 12 13 l2_7 l7_10 l10_12 l12_13
private lemma o451 (g:Ctx):T g 2 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 2 7 10 13 14 l2_7 l7_10 l10_13 l13_14
private lemma o452 (g:Ctx):T g 2 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 2 7 11 12 13 l2_7 l7_11 l11_12 l12_13
private lemma o453 (g:Ctx):T g 2 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 2 8 11 12 13 l2_8 l8_11 l11_12 l12_13
private lemma o454 (g:Ctx):T g 2 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 2 9 11 12 13 l2_9 l9_11 l11_12 l12_13
private lemma o455 (g:Ctx):T g 3 4 5→T g 4 5 6→T g 5 6 7→False:=k5 g 3 4 5 6 7 l3_4 l4_5 l5_6 l6_7
private lemma o456 (g:Ctx):T g 3 4 5→T g 4 5 8→T g 5 8 10→False:=k5 g 3 4 5 8 10 l3_4 l4_5 l5_8 l8_10
private lemma o457 (g:Ctx):T g 3 4 5→T g 4 5 8→T g 5 8 13→False:=k5 g 3 4 5 8 13 l3_4 l4_5 l5_8 l8_13
private lemma o458 (g:Ctx):T g 3 4 6→T g 4 6 7→T g 6 7 10→False:=k5 g 3 4 6 7 10 l3_4 l4_6 l6_7 l7_10
private lemma o459 (g:Ctx):T g 3 4 6→T g 4 6 8→T g 6 8 10→False:=k5 g 3 4 6 8 10 l3_4 l4_6 l6_8 l8_10
private lemma o460 (g:Ctx):T g 3 4 6→T g 4 6 8→T g 6 8 12→False:=k5 g 3 4 6 8 12 l3_4 l4_6 l6_8 l8_12
private lemma o461 (g:Ctx):T g 3 4 6→T g 4 6 8→T g 6 8 13→False:=k5 g 3 4 6 8 13 l3_4 l4_6 l6_8 l8_13
private lemma o462 (g:Ctx):T g 3 4 6→T g 4 6 10→T g 6 10 12→False:=k5 g 3 4 6 10 12 l3_4 l4_6 l6_10 l10_12
private lemma o463 (g:Ctx):T g 3 4 6→T g 4 6 10→T g 6 10 13→False:=k5 g 3 4 6 10 13 l3_4 l4_6 l6_10 l10_13
private lemma o464 (g:Ctx):T g 3 4 6→T g 4 6 11→T g 6 11 12→False:=k5 g 3 4 6 11 12 l3_4 l4_6 l6_11 l11_12
private lemma o465 (g:Ctx):T g 3 4 6→T g 4 6 12→T g 6 12 13→False:=k5 g 3 4 6 12 13 l3_4 l4_6 l6_12 l12_13
private lemma o466 (g:Ctx):T g 3 4 7→T g 4 7 8→T g 7 8 10→False:=k5 g 3 4 7 8 10 l3_4 l4_7 l7_8 l8_10
private lemma o467 (g:Ctx):T g 3 4 8→T g 4 8 10→T g 8 10 13→False:=k5 g 3 4 8 10 13 l3_4 l4_8 l8_10 l10_13
private lemma o468 (g:Ctx):T g 3 4 8→T g 4 8 11→T g 8 11 14→False:=k5 g 3 4 8 11 14 l3_4 l4_8 l8_11 l11_14
private lemma o469 (g:Ctx):T g 3 4 9→T g 4 9 10→T g 9 10 12→False:=k5 g 3 4 9 10 12 l3_4 l4_9 l9_10 l10_12
private lemma o470 (g:Ctx):T g 3 4 9→T g 4 9 10→T g 9 10 13→False:=k5 g 3 4 9 10 13 l3_4 l4_9 l9_10 l10_13
private lemma o471 (g:Ctx):T g 3 4 9→T g 4 9 11→T g 9 11 12→False:=k5 g 3 4 9 11 12 l3_4 l4_9 l9_11 l11_12
private lemma o472 (g:Ctx):T g 3 4 9→T g 4 9 12→T g 9 12 13→False:=k5 g 3 4 9 12 13 l3_4 l4_9 l9_12 l12_13
private lemma o473 (g:Ctx):T g 3 4 11→T g 4 11 12→T g 11 12 13→False:=k5 g 3 4 11 12 13 l3_4 l4_11 l11_12 l12_13
private lemma o474 (g:Ctx):T g 3 5 6→T g 5 6 7→T g 6 7 10→False:=k5 g 3 5 6 7 10 l3_5 l5_6 l6_7 l7_10
private lemma o475 (g:Ctx):T g 3 5 6→T g 5 6 8→T g 6 8 10→False:=k5 g 3 5 6 8 10 l3_5 l5_6 l6_8 l8_10
private lemma o476 (g:Ctx):T g 3 5 6→T g 5 6 8→T g 6 8 13→False:=k5 g 3 5 6 8 13 l3_5 l5_6 l6_8 l8_13
private lemma o477 (g:Ctx):T g 3 5 6→T g 5 6 10→T g 6 10 12→False:=k5 g 3 5 6 10 12 l3_5 l5_6 l6_10 l10_12
private lemma o478 (g:Ctx):T g 3 5 6→T g 5 6 10→T g 6 10 13→False:=k5 g 3 5 6 10 13 l3_5 l5_6 l6_10 l10_13
private lemma o479 (g:Ctx):T g 3 5 6→T g 5 6 11→T g 6 11 12→False:=k5 g 3 5 6 11 12 l3_5 l5_6 l6_11 l11_12
private lemma o480 (g:Ctx):T g 3 5 6→T g 5 6 11→T g 6 11 13→False:=k5 g 3 5 6 11 13 l3_5 l5_6 l6_11 l11_13
private lemma o481 (g:Ctx):T g 3 5 6→T g 5 6 12→T g 6 12 13→False:=k5 g 3 5 6 12 13 l3_5 l5_6 l6_12 l12_13
private lemma o482 (g:Ctx):T g 3 6 7→T g 6 7 10→T g 7 10 13→False:=k5 g 3 6 7 10 13 l3_6 l6_7 l7_10 l10_13
private lemma o483 (g:Ctx):T g 3 6 8→T g 6 8 10→T g 8 10 14→False:=k5 g 3 6 8 10 14 l3_6 l6_8 l8_10 l10_14
private lemma o484 (g:Ctx):T g 3 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 3 6 8 12 13 l3_6 l6_8 l8_12 l12_13
private lemma o485 (g:Ctx):T g 3 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 3 6 9 11 12 l3_6 l6_9 l9_11 l11_12
private lemma o486 (g:Ctx):T g 3 6 9→T g 6 9 12→T g 9 12 13→False:=k5 g 3 6 9 12 13 l3_6 l6_9 l9_12 l12_13
private lemma o487 (g:Ctx):T g 3 7 8→T g 7 8 10→T g 8 10 12→False:=k5 g 3 7 8 10 12 l3_7 l7_8 l8_10 l10_12
private lemma o488 (g:Ctx):T g 3 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 3 7 8 10 13 l3_7 l7_8 l8_10 l10_13
private lemma o489 (g:Ctx):T g 3 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 3 7 8 12 13 l3_7 l7_8 l8_12 l12_13
private lemma o490 (g:Ctx):T g 3 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 3 7 8 13 14 l3_7 l7_8 l8_13 l13_14
private lemma o491 (g:Ctx):T g 3 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 3 7 10 12 13 l3_7 l7_10 l10_12 l12_13
private lemma o492 (g:Ctx):T g 3 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 3 7 10 13 14 l3_7 l7_10 l10_13 l13_14
private lemma o493 (g:Ctx):T g 3 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 3 7 11 12 13 l3_7 l7_11 l11_12 l12_13
private lemma o494 (g:Ctx):T g 3 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 3 8 11 12 13 l3_8 l8_11 l11_12 l12_13
private lemma o495 (g:Ctx):T g 3 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 3 9 11 12 13 l3_9 l9_11 l11_12 l12_13
private lemma o496 (g:Ctx):T g 3 9 11→T g 9 11 12→T g 11 12 14→False:=k5 g 3 9 11 12 14 l3_9 l9_11 l11_12 l12_14
private lemma o497 (g:Ctx):T g 3 9 11→T g 9 11 12→T g 11 12 15→False:=k5 g 3 9 11 12 15 l3_9 l9_11 l11_12 l12_15
private lemma o498 (g:Ctx):T g 4 5 6→T g 5 6 7→T g 6 7 10→False:=k5 g 4 5 6 7 10 l4_5 l5_6 l6_7 l7_10
private lemma o499 (g:Ctx):T g 4 5 6→T g 5 6 7→T g 6 7 11→False:=k5 g 4 5 6 7 11 l4_5 l5_6 l6_7 l7_11
private lemma o500 (g:Ctx):T g 4 5 6→T g 5 6 7→T g 6 7 12→False:=k5 g 4 5 6 7 12 l4_5 l5_6 l6_7 l7_12
private lemma o501 (g:Ctx):T g 4 5 6→T g 5 6 7→T g 6 7 13→False:=k5 g 4 5 6 7 13 l4_5 l5_6 l6_7 l7_13
private lemma o502 (g:Ctx):T g 4 5 6→T g 5 6 8→T g 6 8 10→False:=k5 g 4 5 6 8 10 l4_5 l5_6 l6_8 l8_10
private lemma o503 (g:Ctx):T g 4 5 6→T g 5 6 8→T g 6 8 12→False:=k5 g 4 5 6 8 12 l4_5 l5_6 l6_8 l8_12
private lemma o504 (g:Ctx):T g 4 5 6→T g 5 6 8→T g 6 8 13→False:=k5 g 4 5 6 8 13 l4_5 l5_6 l6_8 l8_13
private lemma o505 (g:Ctx):T g 4 5 6→T g 5 6 10→T g 6 10 12→False:=k5 g 4 5 6 10 12 l4_5 l5_6 l6_10 l10_12
private lemma o506 (g:Ctx):T g 4 5 6→T g 5 6 10→T g 6 10 13→False:=k5 g 4 5 6 10 13 l4_5 l5_6 l6_10 l10_13
private lemma o507 (g:Ctx):T g 4 5 6→T g 5 6 10→T g 6 10 14→False:=k5 g 4 5 6 10 14 l4_5 l5_6 l6_10 l10_14
private lemma o508 (g:Ctx):T g 4 5 6→T g 5 6 11→T g 6 11 12→False:=k5 g 4 5 6 11 12 l4_5 l5_6 l6_11 l11_12
private lemma o509 (g:Ctx):T g 4 5 6→T g 5 6 11→T g 6 11 13→False:=k5 g 4 5 6 11 13 l4_5 l5_6 l6_11 l11_13
private lemma o510 (g:Ctx):T g 4 5 6→T g 5 6 12→T g 6 12 13→False:=k5 g 4 5 6 12 13 l4_5 l5_6 l6_12 l12_13
private lemma o511 (g:Ctx):T g 4 5 6→T g 5 6 12→T g 6 12 14→False:=k5 g 4 5 6 12 14 l4_5 l5_6 l6_12 l12_14
private lemma o512 (g:Ctx):T g 4 5 6→T g 5 6 13→T g 6 13 14→False:=k5 g 4 5 6 13 14 l4_5 l5_6 l6_13 l13_14
private lemma o513 (g:Ctx):T g 4 5 7→T g 5 7 12→T g 7 12 13→False:=k5 g 4 5 7 12 13 l4_5 l5_7 l7_12 l12_13
private lemma o514 (g:Ctx):T g 4 5 7→T g 5 7 13→T g 7 13 14→False:=k5 g 4 5 7 13 14 l4_5 l5_7 l7_13 l13_14
private lemma o515 (g:Ctx):T g 4 5 8→T g 5 8 9→T g 8 9 10→False:=k5 g 4 5 8 9 10 l4_5 l5_8 l8_9 l9_10
private lemma o516 (g:Ctx):T g 4 5 8→T g 5 8 10→T g 8 10 12→False:=k5 g 4 5 8 10 12 l4_5 l5_8 l8_10 l10_12
private lemma o517 (g:Ctx):T g 4 5 8→T g 5 8 10→T g 8 10 13→False:=k5 g 4 5 8 10 13 l4_5 l5_8 l8_10 l10_13
private lemma o518 (g:Ctx):T g 4 5 8→T g 5 8 12→T g 8 12 13→False:=k5 g 4 5 8 12 13 l4_5 l5_8 l8_12 l12_13
private lemma o519 (g:Ctx):T g 4 5 8→T g 5 8 13→T g 8 13 14→False:=k5 g 4 5 8 13 14 l4_5 l5_8 l8_13 l13_14
private lemma o520 (g:Ctx):T g 4 5 10→T g 5 10 12→T g 10 12 13→False:=k5 g 4 5 10 12 13 l4_5 l5_10 l10_12 l12_13
private lemma o521 (g:Ctx):T g 4 5 10→T g 5 10 13→T g 10 13 14→False:=k5 g 4 5 10 13 14 l4_5 l5_10 l10_13 l13_14
private lemma o522 (g:Ctx):T g 4 5 11→T g 5 11 12→T g 11 12 13→False:=k5 g 4 5 11 12 13 l4_5 l5_11 l11_12 l12_13
private lemma o523 (g:Ctx):T g 4 6 8→T g 6 8 9→T g 8 9 10→False:=k5 g 4 6 8 9 10 l4_6 l6_8 l8_9 l9_10
private lemma o524 (g:Ctx):T g 4 6 8→T g 6 8 10→T g 8 10 12→False:=k5 g 4 6 8 10 12 l4_6 l6_8 l8_10 l10_12
private lemma o525 (g:Ctx):T g 4 6 8→T g 6 8 10→T g 8 10 13→False:=k5 g 4 6 8 10 13 l4_6 l6_8 l8_10 l10_13
private lemma o526 (g:Ctx):T g 4 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 4 6 8 12 13 l4_6 l6_8 l8_12 l12_13
private lemma o527 (g:Ctx):T g 4 6 8→T g 6 8 13→T g 8 13 14→False:=k5 g 4 6 8 13 14 l4_6 l6_8 l8_13 l13_14
private lemma o528 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 12→False:=k5 g 4 6 9 11 12 l4_6 l6_9 l9_11 l11_12
private lemma o529 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 13→False:=k5 g 4 6 9 11 13 l4_6 l6_9 l9_11 l11_13
private lemma o530 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 14→False:=k5 g 4 6 9 11 14 l4_6 l6_9 l9_11 l11_14
private lemma o531 (g:Ctx):T g 4 6 9→T g 6 9 11→T g 9 11 15→False:=k5 g 4 6 9 11 15 l4_6 l6_9 l9_11 l11_15
private lemma o532 (g:Ctx):T g 4 6 9→T g 6 9 12→T g 9 12 13→False:=k5 g 4 6 9 12 13 l4_6 l6_9 l9_12 l12_13
private lemma o533 (g:Ctx):T g 4 6 10→T g 6 10 12→T g 10 12 13→False:=k5 g 4 6 10 12 13 l4_6 l6_10 l10_12 l12_13
private lemma o534 (g:Ctx):T g 4 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 4 6 11 12 13 l4_6 l6_11 l11_12 l12_13
private lemma o535 (g:Ctx):T g 4 7 8→T g 7 8 10→T g 8 10 13→False:=k5 g 4 7 8 10 13 l4_7 l7_8 l8_10 l10_13
private lemma o536 (g:Ctx):T g 4 7 8→T g 7 8 10→T g 8 10 14→False:=k5 g 4 7 8 10 14 l4_7 l7_8 l8_10 l10_14
private lemma o537 (g:Ctx):T g 4 7 8→T g 7 8 10→T g 8 10 15→False:=k5 g 4 7 8 10 15 l4_7 l7_8 l8_10 l10_15
private lemma o538 (g:Ctx):T g 4 7 8→T g 7 8 12→T g 8 12 13→False:=k5 g 4 7 8 12 13 l4_7 l7_8 l8_12 l12_13
private lemma o539 (g:Ctx):T g 4 7 8→T g 7 8 13→T g 8 13 14→False:=k5 g 4 7 8 13 14 l4_7 l7_8 l8_13 l13_14
private lemma o540 (g:Ctx):T g 4 7 8→T g 7 8 13→T g 8 13 15→False:=k5 g 4 7 8 13 15 l4_7 l7_8 l8_13 l13_15
private lemma o541 (g:Ctx):T g 4 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 4 7 10 12 13 l4_7 l7_10 l10_12 l12_13
private lemma o542 (g:Ctx):T g 4 7 10→T g 7 10 13→T g 10 13 14→False:=k5 g 4 7 10 13 14 l4_7 l7_10 l10_13 l13_14
private lemma o543 (g:Ctx):T g 4 7 10→T g 7 10 13→T g 10 13 15→False:=k5 g 4 7 10 13 15 l4_7 l7_10 l10_13 l13_15
private lemma o544 (g:Ctx):T g 4 7 11→T g 7 11 12→T g 11 12 13→False:=k5 g 4 7 11 12 13 l4_7 l7_11 l11_12 l12_13
private lemma o545 (g:Ctx):T g 4 7 13→T g 7 13 14→T g 13 14 15→False:=k5 g 4 7 13 14 15 l4_7 l7_13 l13_14 l14_15
private lemma o546 (g:Ctx):T g 4 8 9→T g 8 9 11→T g 9 11 14→False:=k5 g 4 8 9 11 14 l4_8 l8_9 l9_11 l11_14
private lemma o547 (g:Ctx):T g 4 8 9→T g 8 9 12→T g 9 12 13→False:=k5 g 4 8 9 12 13 l4_8 l8_9 l9_12 l12_13
private lemma o548 (g:Ctx):T g 4 8 11→T g 8 11 12→T g 11 12 13→False:=k5 g 4 8 11 12 13 l4_8 l8_11 l11_12 l12_13
private lemma o549 (g:Ctx):T g 4 8 13→T g 8 13 14→T g 13 14 15→False:=k5 g 4 8 13 14 15 l4_8 l8_13 l13_14 l14_15
private lemma o550 (g:Ctx):T g 4 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 4 9 11 12 13 l4_9 l9_11 l11_12 l12_13
private lemma o551 (g:Ctx):T g 4 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 4 10 13 14 15 l4_10 l10_13 l13_14 l14_15
private lemma o552 (g:Ctx):T g 5 6 7→T g 6 7 10→T g 7 10 12→False:=k5 g 5 6 7 10 12 l5_6 l6_7 l7_10 l10_12
private lemma o553 (g:Ctx):T g 5 6 7→T g 6 7 10→T g 7 10 13→False:=k5 g 5 6 7 10 13 l5_6 l6_7 l7_10 l10_13
private lemma o554 (g:Ctx):T g 5 6 7→T g 6 7 12→T g 7 12 13→False:=k5 g 5 6 7 12 13 l5_6 l6_7 l7_12 l12_13
private lemma o555 (g:Ctx):T g 5 6 7→T g 6 7 13→T g 7 13 14→False:=k5 g 5 6 7 13 14 l5_6 l6_7 l7_13 l13_14
private lemma o556 (g:Ctx):T g 5 6 8→T g 6 8 9→T g 8 9 10→False:=k5 g 5 6 8 9 10 l5_6 l6_8 l8_9 l9_10
private lemma o557 (g:Ctx):T g 5 6 8→T g 6 8 10→T g 8 10 12→False:=k5 g 5 6 8 10 12 l5_6 l6_8 l8_10 l10_12
private lemma o558 (g:Ctx):T g 5 6 8→T g 6 8 10→T g 8 10 13→False:=k5 g 5 6 8 10 13 l5_6 l6_8 l8_10 l10_13
private lemma o559 (g:Ctx):T g 5 6 8→T g 6 8 12→T g 8 12 13→False:=k5 g 5 6 8 12 13 l5_6 l6_8 l8_12 l12_13
private lemma o560 (g:Ctx):T g 5 6 8→T g 6 8 13→T g 8 13 14→False:=k5 g 5 6 8 13 14 l5_6 l6_8 l8_13 l13_14
private lemma o561 (g:Ctx):T g 5 6 10→T g 6 10 12→T g 10 12 14→False:=k5 g 5 6 10 12 14 l5_6 l6_10 l10_12 l12_14
private lemma o562 (g:Ctx):T g 5 6 10→T g 6 10 14→T g 10 14 15→False:=k5 g 5 6 10 14 15 l5_6 l6_10 l10_14 l14_15
private lemma o563 (g:Ctx):T g 5 6 11→T g 6 11 12→T g 11 12 13→False:=k5 g 5 6 11 12 13 l5_6 l6_11 l11_12 l12_13
private lemma o564 (g:Ctx):T g 5 6 11→T g 6 11 12→T g 11 12 14→False:=k5 g 5 6 11 12 14 l5_6 l6_11 l11_12 l12_14
private lemma o565 (g:Ctx):T g 5 6 13→T g 6 13 14→T g 13 14 15→False:=k5 g 5 6 13 14 15 l5_6 l6_13 l13_14 l14_15
private lemma o566 (g:Ctx):T g 5 7 10→T g 7 10 12→T g 10 12 13→False:=k5 g 5 7 10 12 13 l5_7 l7_10 l10_12 l12_13
private lemma o567 (g:Ctx):T g 5 7 10→T g 7 10 14→T g 10 14 15→False:=k5 g 5 7 10 14 15 l5_7 l7_10 l10_14 l14_15
private lemma o568 (g:Ctx):T g 5 7 13→T g 7 13 14→T g 13 14 15→False:=k5 g 5 7 13 14 15 l5_7 l7_13 l13_14 l14_15
private lemma o569 (g:Ctx):T g 5 8 9→T g 8 9 11→T g 9 11 14→False:=k5 g 5 8 9 11 14 l5_8 l8_9 l9_11 l11_14
private lemma o570 (g:Ctx):T g 5 8 11→T g 8 11 12→T g 11 12 14→False:=k5 g 5 8 11 12 14 l5_8 l8_11 l11_12 l12_14
private lemma o571 (g:Ctx):T g 5 8 12→T g 8 12 14→T g 12 14 15→False:=k5 g 5 8 12 14 15 l5_8 l8_12 l12_14 l14_15
private lemma o572 (g:Ctx):T g 5 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 5 9 11 12 13 l5_9 l9_11 l11_12 l12_13
private lemma o573 (g:Ctx):T g 5 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 5 10 13 14 15 l5_10 l10_13 l13_14 l14_15
private lemma o574 (g:Ctx):T g 6 8 10→T g 8 10 12→T g 10 12 13→False:=k5 g 6 8 10 12 13 l6_8 l8_10 l10_12 l12_13
private lemma o575 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 13→False:=k5 g 6 9 11 12 13 l6_9 l9_11 l11_12 l12_13
private lemma o576 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 14→False:=k5 g 6 9 11 12 14 l6_9 l9_11 l11_12 l12_14
private lemma o577 (g:Ctx):T g 6 9 11→T g 9 11 12→T g 11 12 15→False:=k5 g 6 9 11 12 15 l6_9 l9_11 l11_12 l12_15
private lemma o578 (g:Ctx):T g 6 9 11→T g 9 11 13→T g 11 13 14→False:=k5 g 6 9 11 13 14 l6_9 l9_11 l11_13 l13_14
private lemma o579 (g:Ctx):T g 6 9 11→T g 9 11 14→T g 11 14 15→False:=k5 g 6 9 11 14 15 l6_9 l9_11 l11_14 l14_15
private lemma o580 (g:Ctx):T g 6 9 12→T g 9 12 13→T g 12 13 15→False:=k5 g 6 9 12 13 15 l6_9 l9_12 l12_13 l13_15
private lemma o581 (g:Ctx):T g 6 9 13→T g 9 13 14→T g 13 14 15→False:=k5 g 6 9 13 14 15 l6_9 l9_13 l13_14 l14_15
private lemma o582 (g:Ctx):T g 6 10 12→T g 10 12 14→T g 12 14 15→False:=k5 g 6 10 12 14 15 l6_10 l10_12 l12_14 l14_15
private lemma o583 (g:Ctx):T g 7 8 10→T g 8 10 12→T g 10 12 13→False:=k5 g 7 8 10 12 13 l7_8 l8_10 l10_12 l12_13
private lemma o584 (g:Ctx):T g 7 8 10→T g 8 10 12→T g 10 12 14→False:=k5 g 7 8 10 12 14 l7_8 l8_10 l10_12 l12_14
private lemma o585 (g:Ctx):T g 7 8 10→T g 8 10 12→T g 10 12 15→False:=k5 g 7 8 10 12 15 l7_8 l8_10 l10_12 l12_15
private lemma o586 (g:Ctx):T g 7 8 10→T g 8 10 13→T g 10 13 14→False:=k5 g 7 8 10 13 14 l7_8 l8_10 l10_13 l13_14
private lemma o587 (g:Ctx):T g 7 8 10→T g 8 10 13→T g 10 13 15→False:=k5 g 7 8 10 13 15 l7_8 l8_10 l10_13 l13_15
private lemma o588 (g:Ctx):T g 7 8 10→T g 8 10 14→T g 10 14 15→False:=k5 g 7 8 10 14 15 l7_8 l8_10 l10_14 l14_15
private lemma o589 (g:Ctx):T g 7 8 12→T g 8 12 13→T g 12 13 15→False:=k5 g 7 8 12 13 15 l7_8 l8_12 l12_13 l13_15
private lemma o590 (g:Ctx):T g 7 8 12→T g 8 12 14→T g 12 14 15→False:=k5 g 7 8 12 14 15 l7_8 l8_12 l12_14 l14_15
private lemma o591 (g:Ctx):T g 7 8 13→T g 8 13 14→T g 13 14 15→False:=k5 g 7 8 13 14 15 l7_8 l8_13 l13_14 l14_15
private lemma o592 (g:Ctx):T g 7 10 12→T g 10 12 13→T g 12 13 15→False:=k5 g 7 10 12 13 15 l7_10 l10_12 l12_13 l13_15
private lemma o593 (g:Ctx):T g 7 10 12→T g 10 12 14→T g 12 14 15→False:=k5 g 7 10 12 14 15 l7_10 l10_12 l12_14 l14_15
private lemma o594 (g:Ctx):T g 7 10 13→T g 10 13 14→T g 13 14 15→False:=k5 g 7 10 13 14 15 l7_10 l10_13 l13_14 l14_15
private lemma o595 (g:Ctx):T g 7 11 12→T g 11 12 13→T g 12 13 15→False:=k5 g 7 11 12 13 15 l7_11 l11_12 l12_13 l13_15
private lemma o596 (g:Ctx):T g 7 11 13→T g 11 13 14→T g 13 14 15→False:=k5 g 7 11 13 14 15 l7_11 l11_13 l13_14 l14_15
private lemma o597 (g:Ctx):T g 8 9 12→T g 9 12 14→T g 12 14 15→False:=k5 g 8 9 12 14 15 l8_9 l9_12 l12_14 l14_15
private lemma o598 (g:Ctx):T g 8 9 13→T g 9 13 14→T g 13 14 15→False:=k5 g 8 9 13 14 15 l8_9 l9_13 l13_14 l14_15
private lemma o599 (g:Ctx):T g 8 11 12→T g 11 12 13→T g 12 13 15→False:=k5 g 8 11 12 13 15 l8_11 l11_12 l12_13 l13_15
private lemma o600 (g:Ctx):T g 8 11 12→T g 11 12 14→T g 12 14 15→False:=k5 g 8 11 12 14 15 l8_11 l11_12 l12_14 l14_15
private lemma o601 (g:Ctx):T g 8 11 13→T g 11 13 14→T g 13 14 15→False:=k5 g 8 11 13 14 15 l8_11 l11_13 l13_14 l14_15
private lemma o602 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 9→False:=k6 g 0 1 2 3 4 9 l0_1 l1_2 l2_3 l3_4 l4_9
private lemma o603 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 11→False:=k6 g 0 1 2 3 4 11 l0_1 l1_2 l2_3 l3_4 l4_11
private lemma o604 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 12→False:=k6 g 0 1 2 3 4 12 l0_1 l1_2 l2_3 l3_4 l4_12
private lemma o605 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 13→False:=k6 g 0 1 2 3 4 13 l0_1 l1_2 l2_3 l3_4 l4_13
private lemma o606 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 14→False:=k6 g 0 1 2 3 4 14 l0_1 l1_2 l2_3 l3_4 l4_14
private lemma o607 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 4→F g 3 4 15→False:=k6 g 0 1 2 3 4 15 l0_1 l1_2 l2_3 l3_4 l4_15
private lemma o608 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 6→F g 3 6 9→False:=k6 g 0 1 2 3 6 9 l0_1 l1_2 l2_3 l3_6 l6_9
private lemma o609 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 6→F g 3 6 11→False:=k6 g 0 1 2 3 6 11 l0_1 l1_2 l2_3 l3_6 l6_11
private lemma o610 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 8→F g 3 8 9→False:=k6 g 0 1 2 3 8 9 l0_1 l1_2 l2_3 l3_8 l8_9
private lemma o611 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 11→False:=k6 g 0 1 2 3 9 11 l0_1 l1_2 l2_3 l3_9 l9_11
private lemma o612 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 12→False:=k6 g 0 1 2 3 9 12 l0_1 l1_2 l2_3 l3_9 l9_12
private lemma o613 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 13→False:=k6 g 0 1 2 3 9 13 l0_1 l1_2 l2_3 l3_9 l9_13
private lemma o614 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 14→False:=k6 g 0 1 2 3 9 14 l0_1 l1_2 l2_3 l3_9 l9_14
private lemma o615 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 9→F g 3 9 15→False:=k6 g 0 1 2 3 9 15 l0_1 l1_2 l2_3 l3_9 l9_15
private lemma o616 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 10→F g 3 10 11→False:=k6 g 0 1 2 3 10 11 l0_1 l1_2 l2_3 l3_10 l10_11
private lemma o617 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 11→F g 3 11 12→False:=k6 g 0 1 2 3 11 12 l0_1 l1_2 l2_3 l3_11 l11_12
private lemma o618 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 11→F g 3 11 13→False:=k6 g 0 1 2 3 11 13 l0_1 l1_2 l2_3 l3_11 l11_13
private lemma o619 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 11→F g 3 11 14→False:=k6 g 0 1 2 3 11 14 l0_1 l1_2 l2_3 l3_11 l11_14
private lemma o620 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 11→F g 3 11 15→False:=k6 g 0 1 2 3 11 15 l0_1 l1_2 l2_3 l3_11 l11_15
private lemma o621 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 13→False:=k6 g 0 1 2 3 12 13 l0_1 l1_2 l2_3 l3_12 l12_13
private lemma o622 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 14→False:=k6 g 0 1 2 3 12 14 l0_1 l1_2 l2_3 l3_12 l12_14
private lemma o623 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 12→F g 3 12 15→False:=k6 g 0 1 2 3 12 15 l0_1 l1_2 l2_3 l3_12 l12_15
private lemma o624 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 13→F g 3 13 14→False:=k6 g 0 1 2 3 13 14 l0_1 l1_2 l2_3 l3_13 l13_14
private lemma o625 (g:Ctx):F g 0 1 2→F g 1 2 3→F g 2 3 14→F g 3 14 15→False:=k6 g 0 1 2 3 14 15 l0_1 l1_2 l2_3 l3_14 l14_15
private lemma o626 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=k6 g 0 1 2 4 6 9 l0_1 l1_2 l2_4 l4_6 l6_9
private lemma o627 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 9→F g 4 9 11→False:=k6 g 0 1 2 4 9 11 l0_1 l1_2 l2_4 l4_9 l9_11
private lemma o628 (g:Ctx):F g 0 1 2→F g 1 2 4→F g 2 4 9→F g 4 9 12→False:=k6 g 0 1 2 4 9 12 l0_1 l1_2 l2_4 l4_9 l9_12
private lemma o629 (g:Ctx):F g 0 1 2→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=k6 g 0 1 2 5 6 9 l0_1 l1_2 l2_5 l5_6 l6_9
private lemma o630 (g:Ctx):F g 0 1 2→F g 1 2 6→F g 2 6 8→F g 6 8 9→False:=k6 g 0 1 2 6 8 9 l0_1 l1_2 l2_6 l6_8 l8_9
private lemma o631 (g:Ctx):F g 0 1 2→F g 1 2 7→F g 2 7 8→F g 7 8 9→False:=k6 g 0 1 2 7 8 9 l0_1 l1_2 l2_7 l7_8 l8_9
private lemma o632 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 11→F g 9 11 14→False:=k6 g 0 1 2 9 11 14 l0_1 l1_2 l2_9 l9_11 l11_14
private lemma o633 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 12→F g 9 12 13→False:=k6 g 0 1 2 9 12 13 l0_1 l1_2 l2_9 l9_12 l12_13
private lemma o634 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 12→F g 9 12 14→False:=k6 g 0 1 2 9 12 14 l0_1 l1_2 l2_9 l9_12 l12_14
private lemma o635 (g:Ctx):F g 0 1 2→F g 1 2 9→F g 2 9 14→F g 9 14 15→False:=k6 g 0 1 2 9 14 15 l0_1 l1_2 l2_9 l9_14 l14_15
private lemma o636 (g:Ctx):F g 0 1 2→F g 1 2 12→F g 2 12 13→F g 12 13 14→False:=k6 g 0 1 2 12 13 14 l0_1 l1_2 l2_12 l12_13 l13_14
private lemma o637 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 1 3 4 6 9 l0_1 l1_3 l3_4 l4_6 l6_9
private lemma o638 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 8→F g 4 8 9→False:=k6 g 0 1 3 4 8 9 l0_1 l1_3 l3_4 l4_8 l8_9
private lemma o639 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 9→F g 4 9 11→False:=k6 g 0 1 3 4 9 11 l0_1 l1_3 l3_4 l4_9 l9_11
private lemma o640 (g:Ctx):F g 0 1 3→F g 1 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 0 1 3 4 9 14 l0_1 l1_3 l3_4 l4_9 l9_14
private lemma o641 (g:Ctx):F g 0 1 3→F g 1 3 5→F g 3 5 6→F g 5 6 9→False:=k6 g 0 1 3 5 6 9 l0_1 l1_3 l3_5 l5_6 l6_9
private lemma o642 (g:Ctx):F g 0 1 3→F g 1 3 6→F g 3 6 10→F g 6 10 11→False:=k6 g 0 1 3 6 10 11 l0_1 l1_3 l3_6 l6_10 l10_11
private lemma o643 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 10→F g 9 10 11→False:=k6 g 0 1 3 9 10 11 l0_1 l1_3 l3_9 l9_10 l10_11
private lemma o644 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 0 1 3 9 11 12 l0_1 l1_3 l3_9 l9_11 l11_12
private lemma o645 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 14→False:=k6 g 0 1 3 9 11 14 l0_1 l1_3 l3_9 l9_11 l11_14
private lemma o646 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 11→F g 9 11 15→False:=k6 g 0 1 3 9 11 15 l0_1 l1_3 l3_9 l9_11 l11_15
private lemma o647 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 12→F g 9 12 14→False:=k6 g 0 1 3 9 12 14 l0_1 l1_3 l3_9 l9_12 l12_14
private lemma o648 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 13→F g 9 13 14→False:=k6 g 0 1 3 9 13 14 l0_1 l1_3 l3_9 l9_13 l13_14
private lemma o649 (g:Ctx):F g 0 1 3→F g 1 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 0 1 3 9 14 15 l0_1 l1_3 l3_9 l9_14 l14_15
private lemma o650 (g:Ctx):F g 0 1 3→F g 1 3 11→F g 3 11 14→F g 11 14 15→False:=k6 g 0 1 3 11 14 15 l0_1 l1_3 l3_11 l11_14 l14_15
private lemma o651 (g:Ctx):F g 0 1 4→F g 1 4 5→F g 4 5 6→F g 5 6 9→False:=k6 g 0 1 4 5 6 9 l0_1 l1_4 l4_5 l5_6 l6_9
private lemma o652 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 10→F g 9 10 11→False:=k6 g 0 1 4 9 10 11 l0_1 l1_4 l4_9 l9_10 l10_11
private lemma o653 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 1 4 9 11 12 l0_1 l1_4 l4_9 l9_11 l11_12
private lemma o654 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 0 1 4 9 11 14 l0_1 l1_4 l4_9 l9_11 l11_14
private lemma o655 (g:Ctx):F g 0 1 4→F g 1 4 9→F g 4 9 11→F g 9 11 15→False:=k6 g 0 1 4 9 11 15 l0_1 l1_4 l4_9 l9_11 l11_15
private lemma o656 (g:Ctx):F g 0 1 6→F g 1 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 0 1 6 12 13 14 l0_1 l1_6 l6_12 l12_13 l13_14
private lemma o657 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 1 9 11 12 14 l0_1 l1_9 l9_11 l11_12 l12_14
private lemma o658 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 1 9 11 12 15 l0_1 l1_9 l9_11 l11_12 l12_15
private lemma o659 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 1 9 11 13 14 l0_1 l1_9 l9_11 l11_13 l13_14
private lemma o660 (g:Ctx):F g 0 1 9→F g 1 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 1 9 11 14 15 l0_1 l1_9 l9_11 l11_14 l14_15
private lemma o661 (g:Ctx):F g 0 1 9→F g 1 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 0 1 9 12 13 14 l0_1 l1_9 l9_12 l12_13 l13_14
private lemma o662 (g:Ctx):F g 0 1 9→F g 1 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 0 1 9 12 14 15 l0_1 l1_9 l9_12 l12_14 l14_15
private lemma o663 (g:Ctx):F g 0 1 11→F g 1 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 0 1 11 12 13 14 l0_1 l1_11 l11_12 l12_13 l13_14
private lemma o664 (g:Ctx):F g 0 1 12→F g 1 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 1 12 13 14 15 l0_1 l1_12 l12_13 l13_14 l14_15
private lemma o665 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 0 2 3 4 6 9 l0_2 l2_3 l3_4 l4_6 l6_9
private lemma o666 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 11→False:=k6 g 0 2 3 4 9 11 l0_2 l2_3 l3_4 l4_9 l9_11
private lemma o667 (g:Ctx):F g 0 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 15→False:=k6 g 0 2 3 4 9 15 l0_2 l2_3 l3_4 l4_9 l9_15
private lemma o668 (g:Ctx):F g 0 2 3→F g 2 3 5→F g 3 5 6→F g 5 6 9→False:=k6 g 0 2 3 5 6 9 l0_2 l2_3 l3_5 l5_6 l6_9
private lemma o669 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 8→F g 6 8 9→False:=k6 g 0 2 3 6 8 9 l0_2 l2_3 l3_6 l6_8 l8_9
private lemma o670 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 10→F g 6 10 11→False:=k6 g 0 2 3 6 10 11 l0_2 l2_3 l3_6 l6_10 l10_11
private lemma o671 (g:Ctx):F g 0 2 3→F g 2 3 6→F g 3 6 11→F g 6 11 12→False:=k6 g 0 2 3 6 11 12 l0_2 l2_3 l3_6 l6_11 l11_12
private lemma o672 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 10→F g 9 10 11→False:=k6 g 0 2 3 9 10 11 l0_2 l2_3 l3_9 l9_10 l10_11
private lemma o673 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 0 2 3 9 11 12 l0_2 l2_3 l3_9 l9_11 l11_12
private lemma o674 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 13→False:=k6 g 0 2 3 9 11 13 l0_2 l2_3 l3_9 l9_11 l11_13
private lemma o675 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 14→False:=k6 g 0 2 3 9 11 14 l0_2 l2_3 l3_9 l9_11 l11_14
private lemma o676 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 15→False:=k6 g 0 2 3 9 11 15 l0_2 l2_3 l3_9 l9_11 l11_15
private lemma o677 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 13→F g 9 13 14→False:=k6 g 0 2 3 9 13 14 l0_2 l2_3 l3_9 l9_13 l13_14
private lemma o678 (g:Ctx):F g 0 2 3→F g 2 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 0 2 3 9 14 15 l0_2 l2_3 l3_9 l9_14 l14_15
private lemma o679 (g:Ctx):F g 0 2 3→F g 2 3 11→F g 3 11 12→F g 11 12 13→False:=k6 g 0 2 3 11 12 13 l0_2 l2_3 l3_11 l11_12 l12_13
private lemma o680 (g:Ctx):F g 0 2 3→F g 2 3 11→F g 3 11 14→F g 11 14 15→False:=k6 g 0 2 3 11 14 15 l0_2 l2_3 l3_11 l11_14 l14_15
private lemma o681 (g:Ctx):F g 0 2 3→F g 2 3 12→F g 3 12 14→F g 12 14 15→False:=k6 g 0 2 3 12 14 15 l0_2 l2_3 l3_12 l12_14 l14_15
private lemma o682 (g:Ctx):F g 0 2 4→F g 2 4 5→F g 4 5 6→F g 5 6 9→False:=k6 g 0 2 4 5 6 9 l0_2 l2_4 l4_5 l5_6 l6_9
private lemma o683 (g:Ctx):F g 0 2 4→F g 2 4 6→F g 4 6 10→F g 6 10 11→False:=k6 g 0 2 4 6 10 11 l0_2 l2_4 l4_6 l6_10 l10_11
private lemma o684 (g:Ctx):F g 0 2 4→F g 2 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 0 2 4 9 14 15 l0_2 l2_4 l4_9 l9_14 l14_15
private lemma o685 (g:Ctx):F g 0 2 5→F g 2 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 0 2 5 7 8 9 l0_2 l2_5 l5_7 l7_8 l8_9
private lemma o686 (g:Ctx):F g 0 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 2 9 11 12 14 l0_2 l2_9 l9_11 l11_12 l12_14
private lemma o687 (g:Ctx):F g 0 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 2 9 11 12 15 l0_2 l2_9 l9_11 l11_12 l12_15
private lemma o688 (g:Ctx):F g 0 3 4→F g 3 4 7→F g 4 7 8→F g 7 8 9→False:=k6 g 0 3 4 7 8 9 l0_3 l3_4 l4_7 l7_8 l8_9
private lemma o689 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 10→F g 9 10 11→False:=k6 g 0 3 4 9 10 11 l0_3 l3_4 l4_9 l9_10 l10_11
private lemma o690 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 0 3 4 9 11 12 l0_3 l3_4 l4_9 l9_11 l11_12
private lemma o691 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 0 3 4 9 11 14 l0_3 l3_4 l4_9 l9_11 l11_14
private lemma o692 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 15→False:=k6 g 0 3 4 9 11 15 l0_3 l3_4 l4_9 l9_11 l11_15
private lemma o693 (g:Ctx):F g 0 3 4→F g 3 4 9→F g 4 9 14→F g 9 14 15→False:=k6 g 0 3 4 9 14 15 l0_3 l3_4 l4_9 l9_14 l14_15
private lemma o694 (g:Ctx):F g 0 3 6→F g 3 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 0 3 6 8 10 11 l0_3 l3_6 l6_8 l8_10 l10_11
private lemma o695 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 3 9 11 12 14 l0_3 l3_9 l9_11 l11_12 l12_14
private lemma o696 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 3 9 11 12 15 l0_3 l3_9 l9_11 l11_12 l12_15
private lemma o697 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 3 9 11 13 14 l0_3 l3_9 l9_11 l11_13 l13_14
private lemma o698 (g:Ctx):F g 0 3 9→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 3 9 11 14 15 l0_3 l3_9 l9_11 l11_14 l14_15
private lemma o699 (g:Ctx):F g 0 3 9→F g 3 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 0 3 9 12 14 15 l0_3 l3_9 l9_12 l12_14 l14_15
private lemma o700 (g:Ctx):F g 0 3 12→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 3 12 13 14 15 l0_3 l3_12 l12_13 l13_14 l14_15
private lemma o701 (g:Ctx):F g 0 4 9→F g 4 9 10→F g 9 10 13→F g 10 13 14→False:=k6 g 0 4 9 10 13 14 l0_4 l4_9 l9_10 l10_13 l13_14
private lemma o702 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 0 4 9 11 12 14 l0_4 l4_9 l9_11 l11_12 l12_14
private lemma o703 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 0 4 9 11 12 15 l0_4 l4_9 l9_11 l11_12 l12_15
private lemma o704 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 0 4 9 11 13 14 l0_4 l4_9 l9_11 l11_13 l13_14
private lemma o705 (g:Ctx):F g 0 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 0 4 9 11 14 15 l0_4 l4_9 l9_11 l11_14 l14_15
private lemma o706 (g:Ctx):F g 0 4 9→F g 4 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 0 4 9 12 14 15 l0_4 l4_9 l9_12 l12_14 l14_15
private lemma o707 (g:Ctx):F g 0 4 11→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 0 4 11 12 13 14 l0_4 l4_11 l11_12 l12_13 l13_14
private lemma o708 (g:Ctx):F g 0 4 12→F g 4 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 4 12 13 14 15 l0_4 l4_12 l12_13 l13_14 l14_15
private lemma o709 (g:Ctx):F g 0 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 0 9 11 12 13 14 l0_9 l9_11 l11_12 l12_13 l13_14
private lemma o710 (g:Ctx):F g 0 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 0 9 11 12 14 15 l0_9 l9_11 l11_12 l12_14 l14_15
private lemma o711 (g:Ctx):F g 0 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 9 12 13 14 15 l0_9 l9_12 l12_13 l13_14 l14_15
private lemma o712 (g:Ctx):F g 0 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 0 11 12 13 14 15 l0_11 l11_12 l12_13 l13_14 l14_15
private lemma o713 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 5→F g 4 5 6→False:=k6 g 1 2 3 4 5 6 l1_2 l2_3 l3_4 l4_5 l5_6
private lemma o714 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 5→F g 4 5 9→False:=k6 g 1 2 3 4 5 9 l1_2 l2_3 l3_4 l4_5 l5_9
private lemma o715 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 9→False:=k6 g 1 2 3 4 6 9 l1_2 l2_3 l3_4 l4_6 l6_9
private lemma o716 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 6→F g 4 6 11→False:=k6 g 1 2 3 4 6 11 l1_2 l2_3 l3_4 l4_6 l6_11
private lemma o717 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 7→F g 4 7 11→False:=k6 g 1 2 3 4 7 11 l1_2 l2_3 l3_4 l4_7 l7_11
private lemma o718 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 8→F g 4 8 9→False:=k6 g 1 2 3 4 8 9 l1_2 l2_3 l3_4 l4_8 l8_9
private lemma o719 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 8→F g 4 8 11→False:=k6 g 1 2 3 4 8 11 l1_2 l2_3 l3_4 l4_8 l8_11
private lemma o720 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 11→False:=k6 g 1 2 3 4 9 11 l1_2 l2_3 l3_4 l4_9 l9_11
private lemma o721 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 12→False:=k6 g 1 2 3 4 9 12 l1_2 l2_3 l3_4 l4_9 l9_12
private lemma o722 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 14→False:=k6 g 1 2 3 4 9 14 l1_2 l2_3 l3_4 l4_9 l9_14
private lemma o723 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 9→F g 4 9 15→False:=k6 g 1 2 3 4 9 15 l1_2 l2_3 l3_4 l4_9 l9_15
private lemma o724 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 10→F g 4 10 11→False:=k6 g 1 2 3 4 10 11 l1_2 l2_3 l3_4 l4_10 l10_11
private lemma o725 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 11→F g 4 11 12→False:=k6 g 1 2 3 4 11 12 l1_2 l2_3 l3_4 l4_11 l11_12
private lemma o726 (g:Ctx):F g 1 2 3→F g 2 3 4→F g 3 4 11→F g 4 11 14→False:=k6 g 1 2 3 4 11 14 l1_2 l2_3 l3_4 l4_11 l11_14
private lemma o727 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 6→F g 5 6 9→False:=k6 g 1 2 3 5 6 9 l1_2 l2_3 l3_5 l5_6 l6_9
private lemma o728 (g:Ctx):F g 1 2 3→F g 2 3 5→F g 3 5 8→F g 5 8 9→False:=k6 g 1 2 3 5 8 9 l1_2 l2_3 l3_5 l5_8 l8_9
private lemma o729 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 8→F g 6 8 9→False:=k6 g 1 2 3 6 8 9 l1_2 l2_3 l3_6 l6_8 l8_9
private lemma o730 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 13→False:=k6 g 1 2 3 6 9 13 l1_2 l2_3 l3_6 l6_9 l9_13
private lemma o731 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 9→F g 6 9 15→False:=k6 g 1 2 3 6 9 15 l1_2 l2_3 l3_6 l6_9 l9_15
private lemma o732 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 10→F g 6 10 11→False:=k6 g 1 2 3 6 10 11 l1_2 l2_3 l3_6 l6_10 l10_11
private lemma o733 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 11→F g 6 11 14→False:=k6 g 1 2 3 6 11 14 l1_2 l2_3 l3_6 l6_11 l11_14
private lemma o734 (g:Ctx):F g 1 2 3→F g 2 3 6→F g 3 6 14→F g 6 14 15→False:=k6 g 1 2 3 6 14 15 l1_2 l2_3 l3_6 l6_14 l14_15
private lemma o735 (g:Ctx):F g 1 2 3→F g 2 3 7→F g 3 7 8→F g 7 8 9→False:=k6 g 1 2 3 7 8 9 l1_2 l2_3 l3_7 l7_8 l8_9
private lemma o736 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 10→F g 9 10 11→False:=k6 g 1 2 3 9 10 11 l1_2 l2_3 l3_9 l9_10 l10_11
private lemma o737 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 12→False:=k6 g 1 2 3 9 11 12 l1_2 l2_3 l3_9 l9_11 l11_12
private lemma o738 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 13→False:=k6 g 1 2 3 9 11 13 l1_2 l2_3 l3_9 l9_11 l11_13
private lemma o739 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 14→False:=k6 g 1 2 3 9 11 14 l1_2 l2_3 l3_9 l9_11 l11_14
private lemma o740 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 11→F g 9 11 15→False:=k6 g 1 2 3 9 11 15 l1_2 l2_3 l3_9 l9_11 l11_15
private lemma o741 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 13→False:=k6 g 1 2 3 9 12 13 l1_2 l2_3 l3_9 l9_12 l12_13
private lemma o742 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 12→F g 9 12 14→False:=k6 g 1 2 3 9 12 14 l1_2 l2_3 l3_9 l9_12 l12_14
private lemma o743 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 13→F g 9 13 14→False:=k6 g 1 2 3 9 13 14 l1_2 l2_3 l3_9 l9_13 l13_14
private lemma o744 (g:Ctx):F g 1 2 3→F g 2 3 9→F g 3 9 14→F g 9 14 15→False:=k6 g 1 2 3 9 14 15 l1_2 l2_3 l3_9 l9_14 l14_15
private lemma o745 (g:Ctx):F g 1 2 3→F g 2 3 11→F g 3 11 13→F g 11 13 14→False:=k6 g 1 2 3 11 13 14 l1_2 l2_3 l3_11 l11_13 l13_14
private lemma o746 (g:Ctx):F g 1 2 3→F g 2 3 11→F g 3 11 14→F g 11 14 15→False:=k6 g 1 2 3 11 14 15 l1_2 l2_3 l3_11 l11_14 l14_15
private lemma o747 (g:Ctx):F g 1 2 3→F g 2 3 12→F g 3 12 13→F g 12 13 14→False:=k6 g 1 2 3 12 13 14 l1_2 l2_3 l3_12 l12_13 l13_14
private lemma o748 (g:Ctx):F g 1 2 4→F g 2 4 5→F g 4 5 6→F g 5 6 9→False:=k6 g 1 2 4 5 6 9 l1_2 l2_4 l4_5 l5_6 l6_9
private lemma o749 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 8→F g 6 8 9→False:=k6 g 1 2 4 6 8 9 l1_2 l2_4 l4_6 l6_8 l8_9
private lemma o750 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 10→F g 6 10 11→False:=k6 g 1 2 4 6 10 11 l1_2 l2_4 l4_6 l6_10 l10_11
private lemma o751 (g:Ctx):F g 1 2 4→F g 2 4 6→F g 4 6 11→F g 6 11 12→False:=k6 g 1 2 4 6 11 12 l1_2 l2_4 l4_6 l6_11 l11_12
private lemma o752 (g:Ctx):F g 1 2 4→F g 2 4 7→F g 4 7 8→F g 7 8 9→False:=k6 g 1 2 4 7 8 9 l1_2 l2_4 l4_7 l7_8 l8_9
private lemma o753 (g:Ctx):F g 1 2 4→F g 2 4 8→F g 4 8 10→F g 8 10 11→False:=k6 g 1 2 4 8 10 11 l1_2 l2_4 l4_8 l8_10 l10_11
private lemma o754 (g:Ctx):F g 1 2 4→F g 2 4 8→F g 4 8 13→F g 8 13 14→False:=k6 g 1 2 4 8 13 14 l1_2 l2_4 l4_8 l8_13 l13_14
private lemma o755 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 10→F g 9 10 11→False:=k6 g 1 2 4 9 10 11 l1_2 l2_4 l4_9 l9_10 l10_11
private lemma o756 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 1 2 4 9 11 12 l1_2 l2_4 l4_9 l9_11 l11_12
private lemma o757 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 13→False:=k6 g 1 2 4 9 11 13 l1_2 l2_4 l4_9 l9_11 l11_13
private lemma o758 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 1 2 4 9 11 14 l1_2 l2_4 l4_9 l9_11 l11_14
private lemma o759 (g:Ctx):F g 1 2 4→F g 2 4 9→F g 4 9 11→F g 9 11 15→False:=k6 g 1 2 4 9 11 15 l1_2 l2_4 l4_9 l9_11 l11_15
private lemma o760 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 8→F g 6 8 9→False:=k6 g 1 2 5 6 8 9 l1_2 l2_5 l5_6 l6_8 l8_9
private lemma o761 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 8→F g 6 8 10→False:=k6 g 1 2 5 6 8 10 l1_2 l2_5 l5_6 l6_8 l8_10
private lemma o762 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 8→F g 6 8 13→False:=k6 g 1 2 5 6 8 13 l1_2 l2_5 l5_6 l6_8 l8_13
private lemma o763 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 1 2 5 6 9 12 l1_2 l2_5 l5_6 l6_9 l9_12
private lemma o764 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 13→False:=k6 g 1 2 5 6 9 13 l1_2 l2_5 l5_6 l6_9 l9_13
private lemma o765 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 1 2 5 6 9 14 l1_2 l2_5 l5_6 l6_9 l9_14
private lemma o766 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 9→F g 6 9 15→False:=k6 g 1 2 5 6 9 15 l1_2 l2_5 l5_6 l6_9 l9_15
private lemma o767 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 10→F g 6 10 11→False:=k6 g 1 2 5 6 10 11 l1_2 l2_5 l5_6 l6_10 l10_11
private lemma o768 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 11→F g 6 11 12→False:=k6 g 1 2 5 6 11 12 l1_2 l2_5 l5_6 l6_11 l11_12
private lemma o769 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 11→F g 6 11 13→False:=k6 g 1 2 5 6 11 13 l1_2 l2_5 l5_6 l6_11 l11_13
private lemma o770 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 12→F g 6 12 14→False:=k6 g 1 2 5 6 12 14 l1_2 l2_5 l5_6 l6_12 l12_14
private lemma o771 (g:Ctx):F g 1 2 5→F g 2 5 6→F g 5 6 13→F g 6 13 14→False:=k6 g 1 2 5 6 13 14 l1_2 l2_5 l5_6 l6_13 l13_14
private lemma o772 (g:Ctx):F g 1 2 5→F g 2 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 1 2 5 7 8 9 l1_2 l2_5 l5_7 l7_8 l8_9
private lemma o773 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 10→F g 9 10 11→False:=k6 g 1 2 5 9 10 11 l1_2 l2_5 l5_9 l9_10 l10_11
private lemma o774 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 11→F g 9 11 12→False:=k6 g 1 2 5 9 11 12 l1_2 l2_5 l5_9 l9_11 l11_12
private lemma o775 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 11→F g 9 11 14→False:=k6 g 1 2 5 9 11 14 l1_2 l2_5 l5_9 l9_11 l11_14
private lemma o776 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 12→F g 9 12 13→False:=k6 g 1 2 5 9 12 13 l1_2 l2_5 l5_9 l9_12 l12_13
private lemma o777 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 12→F g 9 12 15→False:=k6 g 1 2 5 9 12 15 l1_2 l2_5 l5_9 l9_12 l12_15
private lemma o778 (g:Ctx):F g 1 2 5→F g 2 5 9→F g 5 9 13→F g 9 13 14→False:=k6 g 1 2 5 9 13 14 l1_2 l2_5 l5_9 l9_13 l13_14
private lemma o779 (g:Ctx):F g 1 2 9→F g 2 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 1 2 9 11 12 15 l1_2 l2_9 l9_11 l11_12 l12_15
private lemma o780 (g:Ctx):F g 1 2 9→F g 2 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 2 9 11 13 14 l1_2 l2_9 l9_11 l11_13 l13_14
private lemma o781 (g:Ctx):F g 1 2 11→F g 2 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 2 11 12 13 14 l1_2 l2_11 l11_12 l12_13 l13_14
private lemma o782 (g:Ctx):F g 1 3 4→F g 3 4 5→F g 4 5 6→F g 5 6 9→False:=k6 g 1 3 4 5 6 9 l1_3 l3_4 l4_5 l5_6 l6_9
private lemma o783 (g:Ctx):F g 1 3 4→F g 3 4 6→F g 4 6 8→F g 6 8 9→False:=k6 g 1 3 4 6 8 9 l1_3 l3_4 l4_6 l6_8 l8_9
private lemma o784 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 10→F g 9 10 11→False:=k6 g 1 3 4 9 10 11 l1_3 l3_4 l4_9 l9_10 l10_11
private lemma o785 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=k6 g 1 3 4 9 11 12 l1_3 l3_4 l4_9 l9_11 l11_12
private lemma o786 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=k6 g 1 3 4 9 11 14 l1_3 l3_4 l4_9 l9_11 l11_14
private lemma o787 (g:Ctx):F g 1 3 4→F g 3 4 9→F g 4 9 11→F g 9 11 15→False:=k6 g 1 3 4 9 11 15 l1_3 l3_4 l4_9 l9_11 l11_15
private lemma o788 (g:Ctx):F g 1 3 6→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 1 3 6 7 8 9 l1_3 l3_6 l6_7 l7_8 l8_9
private lemma o789 (g:Ctx):F g 1 3 6→F g 3 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 1 3 6 8 10 11 l1_3 l3_6 l6_8 l8_10 l10_11
private lemma o790 (g:Ctx):F g 1 3 6→F g 3 6 8→F g 6 8 12→F g 8 12 14→False:=k6 g 1 3 6 8 12 14 l1_3 l3_6 l6_8 l8_12 l12_14
private lemma o791 (g:Ctx):F g 1 3 6→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 1 3 6 11 13 14 l1_3 l3_6 l6_11 l11_13 l13_14
private lemma o792 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 1 3 9 11 12 14 l1_3 l3_9 l9_11 l11_12 l12_14
private lemma o793 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 1 3 9 11 12 15 l1_3 l3_9 l9_11 l11_12 l12_15
private lemma o794 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 3 9 11 13 14 l1_3 l3_9 l9_11 l11_13 l13_14
private lemma o795 (g:Ctx):F g 1 3 9→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 1 3 9 11 14 15 l1_3 l3_9 l9_11 l11_14 l14_15
private lemma o796 (g:Ctx):F g 1 3 9→F g 3 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 3 9 12 13 14 l1_3 l3_9 l9_12 l12_13 l13_14
private lemma o797 (g:Ctx):F g 1 3 9→F g 3 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 1 3 9 12 14 15 l1_3 l3_9 l9_12 l12_14 l14_15
private lemma o798 (g:Ctx):F g 1 3 12→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 3 12 13 14 15 l1_3 l3_12 l12_13 l13_14 l14_15
private lemma o799 (g:Ctx):F g 1 4 5→F g 4 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 1 4 5 7 8 9 l1_4 l4_5 l5_7 l7_8 l8_9
private lemma o800 (g:Ctx):F g 1 4 5→F g 4 5 11→F g 5 11 12→F g 11 12 14→False:=k6 g 1 4 5 11 12 14 l1_4 l4_5 l5_11 l11_12 l12_14
private lemma o801 (g:Ctx):F g 1 4 6→F g 4 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 1 4 6 8 10 11 l1_4 l4_6 l6_8 l8_10 l10_11
private lemma o802 (g:Ctx):F g 1 4 6→F g 4 6 8→F g 6 8 12→F g 8 12 14→False:=k6 g 1 4 6 8 12 14 l1_4 l4_6 l6_8 l8_12 l12_14
private lemma o803 (g:Ctx):F g 1 4 6→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 1 4 6 11 13 14 l1_4 l4_6 l6_11 l11_13 l13_14
private lemma o804 (g:Ctx):F g 1 4 9→F g 4 9 10→F g 9 10 13→F g 10 13 14→False:=k6 g 1 4 9 10 13 14 l1_4 l4_9 l9_10 l10_13 l13_14
private lemma o805 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 1 4 9 11 12 14 l1_4 l4_9 l9_11 l11_12 l12_14
private lemma o806 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 1 4 9 11 12 15 l1_4 l4_9 l9_11 l11_12 l12_15
private lemma o807 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 1 4 9 11 13 14 l1_4 l4_9 l9_11 l11_13 l13_14
private lemma o808 (g:Ctx):F g 1 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 1 4 9 11 14 15 l1_4 l4_9 l9_11 l11_14 l14_15
private lemma o809 (g:Ctx):F g 1 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 1 4 9 12 13 14 l1_4 l4_9 l9_12 l12_13 l13_14
private lemma o810 (g:Ctx):F g 1 4 9→F g 4 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 1 4 9 12 14 15 l1_4 l4_9 l9_12 l12_14 l14_15
private lemma o811 (g:Ctx):F g 1 4 10→F g 4 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 1 4 10 12 13 14 l1_4 l4_10 l10_12 l12_13 l13_14
private lemma o812 (g:Ctx):F g 1 4 11→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 4 11 12 13 14 l1_4 l4_11 l11_12 l12_13 l13_14
private lemma o813 (g:Ctx):F g 1 4 12→F g 4 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 4 12 13 14 15 l1_4 l4_12 l12_13 l13_14 l14_15
private lemma o814 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 1 9 11 12 13 14 l1_9 l9_11 l11_12 l12_13 l13_14
private lemma o815 (g:Ctx):F g 1 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 1 9 11 12 14 15 l1_9 l9_11 l11_12 l12_14 l14_15
private lemma o816 (g:Ctx):F g 1 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 9 12 13 14 15 l1_9 l9_12 l12_13 l13_14 l14_15
private lemma o817 (g:Ctx):F g 1 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 1 11 12 13 14 15 l1_11 l11_12 l12_13 l13_14 l14_15
private lemma o818 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 8→F g 6 8 9→False:=k6 g 2 4 5 6 8 9 l2_4 l4_5 l5_6 l6_8 l8_9
private lemma o819 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 2 4 5 6 9 12 l2_4 l4_5 l5_6 l6_9 l9_12
private lemma o820 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 13→False:=k6 g 2 4 5 6 9 13 l2_4 l4_5 l5_6 l6_9 l9_13
private lemma o821 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 2 4 5 6 9 14 l2_4 l4_5 l5_6 l6_9 l9_14
private lemma o822 (g:Ctx):F g 2 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 15→False:=k6 g 2 4 5 6 9 15 l2_4 l4_5 l5_6 l6_9 l9_15
private lemma o823 (g:Ctx):F g 2 4 5→F g 4 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 2 4 5 7 8 9 l2_4 l4_5 l5_7 l7_8 l8_9
private lemma o824 (g:Ctx):F g 2 4 6→F g 4 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 2 4 6 8 10 11 l2_4 l4_6 l6_8 l8_10 l10_11
private lemma o825 (g:Ctx):F g 2 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 2 4 9 11 13 14 l2_4 l4_9 l9_11 l11_13 l13_14
private lemma o826 (g:Ctx):F g 2 5 6→F g 5 6 8→F g 6 8 9→F g 8 9 15→False:=k6 g 2 5 6 8 9 15 l2_5 l5_6 l6_8 l8_9 l9_15
private lemma o827 (g:Ctx):F g 2 5 6→F g 5 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 2 5 6 8 10 11 l2_5 l5_6 l6_8 l8_10 l10_11
private lemma o828 (g:Ctx):F g 2 5 6→F g 5 6 8→F g 6 8 11→F g 8 11 12→False:=k6 g 2 5 6 8 11 12 l2_5 l5_6 l6_8 l8_11 l11_12
private lemma o829 (g:Ctx):F g 2 5 6→F g 5 6 8→F g 6 8 11→F g 8 11 13→False:=k6 g 2 5 6 8 11 13 l2_5 l5_6 l6_8 l8_11 l11_13
private lemma o830 (g:Ctx):F g 2 5 6→F g 5 6 8→F g 6 8 13→F g 8 13 15→False:=k6 g 2 5 6 8 13 15 l2_5 l5_6 l6_8 l8_13 l13_15
private lemma o831 (g:Ctx):F g 2 5 6→F g 5 6 9→F g 6 9 13→F g 9 13 14→False:=k6 g 2 5 6 9 13 14 l2_5 l5_6 l6_9 l9_13 l13_14
private lemma o832 (g:Ctx):F g 2 5 6→F g 5 6 10→F g 6 10 11→F g 10 11 12→False:=k6 g 2 5 6 10 11 12 l2_5 l5_6 l6_10 l10_11 l11_12
private lemma o833 (g:Ctx):F g 2 5 6→F g 5 6 10→F g 6 10 11→F g 10 11 15→False:=k6 g 2 5 6 10 11 15 l2_5 l5_6 l6_10 l10_11 l11_15
private lemma o834 (g:Ctx):F g 2 5 6→F g 5 6 11→F g 6 11 13→F g 11 13 14→False:=k6 g 2 5 6 11 13 14 l2_5 l5_6 l6_11 l11_13 l13_14
private lemma o835 (g:Ctx):F g 2 5 6→F g 5 6 11→F g 6 11 13→F g 11 13 15→False:=k6 g 2 5 6 11 13 15 l2_5 l5_6 l6_11 l11_13 l13_15
private lemma o836 (g:Ctx):F g 2 5 6→F g 5 6 12→F g 6 12 13→F g 12 13 14→False:=k6 g 2 5 6 12 13 14 l2_5 l5_6 l6_12 l12_13 l13_14
private lemma o837 (g:Ctx):F g 2 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 2 5 7 8 9 14 l2_5 l5_7 l7_8 l8_9 l9_14
private lemma o838 (g:Ctx):F g 2 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 15→False:=k6 g 2 5 7 8 11 15 l2_5 l5_7 l7_8 l8_11 l11_15
private lemma o839 (g:Ctx):F g 2 5 9→F g 5 9 10→F g 9 10 13→F g 10 13 14→False:=k6 g 2 5 9 10 13 14 l2_5 l5_9 l9_10 l10_13 l13_14
private lemma o840 (g:Ctx):F g 2 5 9→F g 5 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 2 5 9 11 13 14 l2_5 l5_9 l9_11 l11_13 l13_14
private lemma o841 (g:Ctx):F g 2 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 2 11 12 13 14 15 l2_11 l11_12 l12_13 l13_14 l14_15
private lemma o842 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 8→F g 6 8 9→False:=k6 g 3 4 5 6 8 9 l3_4 l4_5 l5_6 l6_8 l8_9
private lemma o843 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 8→F g 6 8 12→False:=k6 g 3 4 5 6 8 12 l3_4 l4_5 l5_6 l6_8 l8_12
private lemma o844 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 12→False:=k6 g 3 4 5 6 9 12 l3_4 l4_5 l5_6 l6_9 l9_12
private lemma o845 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 13→False:=k6 g 3 4 5 6 9 13 l3_4 l4_5 l5_6 l6_9 l9_13
private lemma o846 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 14→False:=k6 g 3 4 5 6 9 14 l3_4 l4_5 l5_6 l6_9 l9_14
private lemma o847 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 9→F g 6 9 15→False:=k6 g 3 4 5 6 9 15 l3_4 l4_5 l5_6 l6_9 l9_15
private lemma o848 (g:Ctx):F g 3 4 5→F g 4 5 6→F g 5 6 14→F g 6 14 15→False:=k6 g 3 4 5 6 14 15 l3_4 l4_5 l5_6 l6_14 l14_15
private lemma o849 (g:Ctx):F g 3 4 5→F g 4 5 7→F g 5 7 8→F g 7 8 9→False:=k6 g 3 4 5 7 8 9 l3_4 l4_5 l5_7 l7_8 l8_9
private lemma o850 (g:Ctx):F g 3 4 5→F g 4 5 8→F g 5 8 9→F g 8 9 12→False:=k6 g 3 4 5 8 9 12 l3_4 l4_5 l5_8 l8_9 l9_12
private lemma o851 (g:Ctx):F g 3 4 5→F g 4 5 8→F g 5 8 11→F g 8 11 12→False:=k6 g 3 4 5 8 11 12 l3_4 l4_5 l5_8 l8_11 l11_12
private lemma o852 (g:Ctx):F g 3 4 5→F g 4 5 8→F g 5 8 11→F g 8 11 14→False:=k6 g 3 4 5 8 11 14 l3_4 l4_5 l5_8 l8_11 l11_14
private lemma o853 (g:Ctx):F g 3 4 5→F g 4 5 9→F g 5 9 14→F g 9 14 15→False:=k6 g 3 4 5 9 14 15 l3_4 l4_5 l5_9 l9_14 l14_15
private lemma o854 (g:Ctx):F g 3 4 5→F g 4 5 11→F g 5 11 12→F g 11 12 14→False:=k6 g 3 4 5 11 12 14 l3_4 l4_5 l5_11 l11_12 l12_14
private lemma o855 (g:Ctx):F g 3 4 5→F g 4 5 11→F g 5 11 12→F g 11 12 15→False:=k6 g 3 4 5 11 12 15 l3_4 l4_5 l5_11 l11_12 l12_15
private lemma o856 (g:Ctx):F g 3 4 6→F g 4 6 7→F g 6 7 8→F g 7 8 9→False:=k6 g 3 4 6 7 8 9 l3_4 l4_6 l6_7 l7_8 l8_9
private lemma o857 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 9→F g 8 9 15→False:=k6 g 3 4 6 8 9 15 l3_4 l4_6 l6_8 l8_9 l9_15
private lemma o858 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 10→F g 8 10 11→False:=k6 g 3 4 6 8 10 11 l3_4 l4_6 l6_8 l8_10 l10_11
private lemma o859 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 11→F g 8 11 12→False:=k6 g 3 4 6 8 11 12 l3_4 l4_6 l6_8 l8_11 l11_12
private lemma o860 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 11→F g 8 11 14→False:=k6 g 3 4 6 8 11 14 l3_4 l4_6 l6_8 l8_11 l11_14
private lemma o861 (g:Ctx):F g 3 4 6→F g 4 6 8→F g 6 8 12→F g 8 12 14→False:=k6 g 3 4 6 8 12 14 l3_4 l4_6 l6_8 l8_12 l12_14
private lemma o862 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 14→False:=k6 g 3 4 9 11 12 14 l3_4 l4_9 l9_11 l11_12 l12_14
private lemma o863 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 12→F g 11 12 15→False:=k6 g 3 4 9 11 12 15 l3_4 l4_9 l9_11 l11_12 l12_15
private lemma o864 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 13→F g 11 13 14→False:=k6 g 3 4 9 11 13 14 l3_4 l4_9 l9_11 l11_13 l13_14
private lemma o865 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 9 11 14→F g 11 14 15→False:=k6 g 3 4 9 11 14 15 l3_4 l4_9 l9_11 l11_14 l14_15
private lemma o866 (g:Ctx):F g 3 4 9→F g 4 9 12→F g 9 12 13→F g 12 13 14→False:=k6 g 3 4 9 12 13 14 l3_4 l4_9 l9_12 l12_13 l13_14
private lemma o867 (g:Ctx):F g 3 4 9→F g 4 9 12→F g 9 12 14→F g 12 14 15→False:=k6 g 3 4 9 12 14 15 l3_4 l4_9 l9_12 l12_14 l14_15
private lemma o868 (g:Ctx):F g 3 4 12→F g 4 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 4 12 13 14 15 l3_4 l4_12 l12_13 l13_14 l14_15
private lemma o869 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 12→False:=k6 g 3 5 7 8 9 12 l3_5 l5_7 l7_8 l8_9 l9_12
private lemma o870 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 13→False:=k6 g 3 5 7 8 9 13 l3_5 l5_7 l7_8 l8_9 l9_13
private lemma o871 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 3 5 7 8 9 14 l3_5 l5_7 l7_8 l8_9 l9_14
private lemma o872 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 3 5 7 8 11 12 l3_5 l5_7 l7_8 l8_11 l11_12
private lemma o873 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 13→False:=k6 g 3 5 7 8 11 13 l3_5 l5_7 l7_8 l8_11 l11_13
private lemma o874 (g:Ctx):F g 3 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 14→False:=k6 g 3 5 7 8 11 14 l3_5 l5_7 l7_8 l8_11 l11_14
private lemma o875 (g:Ctx):F g 3 5 7→F g 5 7 10→F g 7 10 11→F g 10 11 14→False:=k6 g 3 5 7 10 11 14 l3_5 l5_7 l7_10 l10_11 l11_14
private lemma o876 (g:Ctx):F g 3 5 7→F g 5 7 10→F g 7 10 13→F g 10 13 14→False:=k6 g 3 5 7 10 13 14 l3_5 l5_7 l7_10 l10_13 l13_14
private lemma o877 (g:Ctx):F g 3 5 11→F g 5 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 3 5 11 12 13 14 l3_5 l5_11 l11_12 l12_13 l13_14
private lemma o878 (g:Ctx):F g 3 6 12→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 6 12 13 14 15 l3_6 l6_12 l12_13 l13_14 l14_15
private lemma o879 (g:Ctx):F g 3 9 11→F g 9 11 12→F g 11 12 13→F g 12 13 14→False:=k6 g 3 9 11 12 13 14 l3_9 l9_11 l11_12 l12_13 l13_14
private lemma o880 (g:Ctx):F g 3 9 11→F g 9 11 12→F g 11 12 14→F g 12 14 15→False:=k6 g 3 9 11 12 14 15 l3_9 l9_11 l11_12 l12_14 l14_15
private lemma o881 (g:Ctx):F g 3 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 3 9 11 13 14 15 l3_9 l9_11 l11_13 l13_14 l14_15
private lemma o882 (g:Ctx):F g 3 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 9 12 13 14 15 l3_9 l9_12 l12_13 l13_14 l14_15
private lemma o883 (g:Ctx):F g 3 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 3 11 12 13 14 15 l3_11 l11_12 l12_13 l13_14 l14_15
private lemma o884 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 12→False:=k6 g 4 5 7 8 9 12 l4_5 l5_7 l7_8 l8_9 l9_12
private lemma o885 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 4 5 7 8 9 14 l4_5 l5_7 l7_8 l8_9 l9_14
private lemma o886 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 9→F g 8 9 15→False:=k6 g 4 5 7 8 9 15 l4_5 l5_7 l7_8 l8_9 l9_15
private lemma o887 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 4 5 7 8 11 12 l4_5 l5_7 l7_8 l8_11 l11_12
private lemma o888 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 13→False:=k6 g 4 5 7 8 11 13 l4_5 l5_7 l7_8 l8_11 l11_13
private lemma o889 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 14→False:=k6 g 4 5 7 8 11 14 l4_5 l5_7 l7_8 l8_11 l11_14
private lemma o890 (g:Ctx):F g 4 5 7→F g 5 7 8→F g 7 8 11→F g 8 11 15→False:=k6 g 4 5 7 8 11 15 l4_5 l5_7 l7_8 l8_11 l11_15
private lemma o891 (g:Ctx):F g 4 5 7→F g 5 7 10→F g 7 10 11→F g 10 11 14→False:=k6 g 4 5 7 10 11 14 l4_5 l5_7 l7_10 l10_11 l11_14
private lemma o892 (g:Ctx):F g 4 5 7→F g 5 7 10→F g 7 10 12→F g 10 12 13→False:=k6 g 4 5 7 10 12 13 l4_5 l5_7 l7_10 l10_12 l12_13
private lemma o893 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=k6 g 4 6 7 8 9 14 l4_6 l6_7 l7_8 l8_9 l9_14
private lemma o894 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=k6 g 4 6 7 8 11 12 l4_6 l6_7 l7_8 l8_11 l11_12
private lemma o895 (g:Ctx):F g 4 6 7→F g 6 7 8→F g 7 8 11→F g 8 11 14→False:=k6 g 4 6 7 8 11 14 l4_6 l6_7 l7_8 l8_11 l11_14
private lemma o896 (g:Ctx):F g 4 6 7→F g 6 7 10→F g 7 10 11→F g 10 11 14→False:=k6 g 4 6 7 10 11 14 l4_6 l6_7 l7_10 l10_11 l11_14
private lemma o897 (g:Ctx):F g 4 6 8→F g 6 8 10→F g 8 10 11→F g 10 11 14→False:=k6 g 4 6 8 10 11 14 l4_6 l6_8 l8_10 l10_11 l11_14
private lemma o898 (g:Ctx):F g 4 9 11→F g 9 11 13→F g 11 13 14→F g 13 14 15→False:=k6 g 4 9 11 13 14 15 l4_9 l9_11 l11_13 l13_14 l14_15
private lemma o899 (g:Ctx):F g 4 9 12→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 9 12 13 14 15 l4_9 l9_12 l12_13 l13_14 l14_15
private lemma o900 (g:Ctx):F g 4 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 4 11 12 13 14 15 l4_11 l11_12 l12_13 l13_14 l14_15
private lemma o901 (g:Ctx):F g 5 7 10→F g 7 10 11→F g 10 11 13→F g 11 13 14→False:=k6 g 5 7 10 11 13 14 l5_7 l7_10 l10_11 l11_13 l13_14
private lemma o902 (g:Ctx):F g 5 7 10→F g 7 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 5 7 10 12 13 14 l5_7 l7_10 l10_12 l12_13 l13_14
private lemma o903 (g:Ctx):F g 6 7 8→F g 7 8 9→F g 8 9 11→F g 9 11 13→False:=k6 g 6 7 8 9 11 13 l6_7 l7_8 l8_9 l9_11 l11_13
private lemma o904 (g:Ctx):F g 6 7 8→F g 7 8 9→F g 8 9 11→F g 9 11 14→False:=k6 g 6 7 8 9 11 14 l6_7 l7_8 l8_9 l9_11 l11_14
private lemma o905 (g:Ctx):F g 6 8 10→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=k6 g 6 8 10 12 13 14 l6_8 l8_10 l10_12 l12_13 l13_14
private lemma o906 (g:Ctx):F g 6 10 12→F g 10 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 6 10 12 13 14 15 l6_10 l10_12 l12_13 l13_14 l14_15
private lemma o907 (g:Ctx):F g 7 10 12→F g 10 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 7 10 12 13 14 15 l7_10 l10_12 l12_13 l13_14 l14_15
private lemma o908 (g:Ctx):F g 8 10 12→F g 10 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 8 10 12 13 14 15 l8_10 l10_12 l12_13 l13_14 l14_15
private lemma o909 (g:Ctx):F g 9 11 12→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=k6 g 9 11 12 13 14 15 l9_11 l11_12 l12_13 l13_14 l14_15
private lemma o910 (g:Ctx):T g 0 1 2→T g 1 2 6→F g 0 4 5→F g 4 5 6→False:=j44 g 0 6 1 2 4 5 l0_1 l1_2 l2_6 l0_4 l4_5 l5_6
private lemma o911 (g:Ctx):T g 0 1 3→T g 1 3 6→F g 0 2 4→F g 2 4 6→False:=j44 g 0 6 1 3 2 4 l0_1 l1_3 l3_6 l0_2 l2_4 l4_6
private lemma o912 (g:Ctx):T g 0 1 3→T g 1 3 6→F g 0 2 5→F g 2 5 6→False:=j44 g 0 6 1 3 2 5 l0_1 l1_3 l3_6 l0_2 l2_5 l5_6
private lemma o913 (g:Ctx):T g 0 1 4→T g 1 4 6→F g 0 2 3→F g 2 3 6→False:=j44 g 0 6 1 4 2 3 l0_1 l1_4 l4_6 l0_2 l2_3 l3_6
private lemma o914 (g:Ctx):T g 0 2 3→T g 2 3 6→F g 0 4 5→F g 4 5 6→False:=j44 g 0 6 2 3 4 5 l0_2 l2_3 l3_6 l0_4 l4_5 l5_6
private lemma o915 (g:Ctx):T g 0 3 4→T g 3 4 6→F g 0 1 2→F g 1 2 6→False:=j44 g 0 6 3 4 1 2 l0_3 l3_4 l4_6 l0_1 l1_2 l2_6
private lemma o916 (g:Ctx):T g 0 1 3→T g 1 3 7→F g 0 2 4→F g 2 4 7→False:=j44 g 0 7 1 3 2 4 l0_1 l1_3 l3_7 l0_2 l2_4 l4_7
private lemma o917 (g:Ctx):T g 0 1 4→T g 1 4 7→F g 0 2 3→F g 2 3 7→False:=j44 g 0 7 1 4 2 3 l0_1 l1_4 l4_7 l0_2 l2_3 l3_7
private lemma o918 (g:Ctx):T g 0 2 5→T g 2 5 7→F g 0 1 4→F g 1 4 7→False:=j44 g 0 7 2 5 1 4 l0_2 l2_5 l5_7 l0_1 l1_4 l4_7
private lemma o919 (g:Ctx):T g 0 2 5→T g 2 5 7→F g 0 3 4→F g 3 4 7→False:=j44 g 0 7 2 5 3 4 l0_2 l2_5 l5_7 l0_3 l3_4 l4_7
private lemma o920 (g:Ctx):T g 0 1 2→T g 1 2 8→F g 0 4 5→F g 4 5 8→False:=j44 g 0 8 1 2 4 5 l0_1 l1_2 l2_8 l0_4 l4_5 l5_8
private lemma o921 (g:Ctx):T g 0 1 9→F g 0 1 2→F g 1 2 3→F g 2 3 9→False:=j35 g 0 9 1 1 2 3 l0_1 l1_9 l0_1 l1_2 l2_3 l3_9
private lemma o922 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 4→F g 3 4 9→False:=j35 g 0 9 1 2 3 4 l0_1 l1_9 l0_2 l2_3 l3_4 l4_9
private lemma o923 (g:Ctx):T g 0 1 9→F g 0 2 3→F g 2 3 6→F g 3 6 9→False:=j35 g 0 9 1 2 3 6 l0_1 l1_9 l0_2 l2_3 l3_6 l6_9
private lemma o924 (g:Ctx):T g 0 1 9→F g 0 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 0 9 1 2 4 6 l0_1 l1_9 l0_2 l2_4 l4_6 l6_9
private lemma o925 (g:Ctx):T g 0 1 9→F g 0 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 0 9 1 2 5 6 l0_1 l1_9 l0_2 l2_5 l5_6 l6_9
private lemma o926 (g:Ctx):T g 0 1 9→F g 0 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 0 9 1 4 5 6 l0_1 l1_9 l0_4 l4_5 l5_6 l6_9
private lemma o927 (g:Ctx):T g 0 1 9→F g 0 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 0 9 1 5 7 8 l0_1 l1_9 l0_5 l5_7 l7_8 l8_9
private lemma o928 (g:Ctx):T g 0 2 9→F g 0 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 0 9 2 4 5 6 l0_2 l2_9 l0_4 l4_5 l5_6 l6_9
private lemma o929 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 4→F g 2 4 9→False:=j35 g 0 9 3 1 2 4 l0_3 l3_9 l0_1 l1_2 l2_4 l4_9
private lemma o930 (g:Ctx):T g 0 3 9→F g 0 1 2→F g 1 2 6→F g 2 6 9→False:=j35 g 0 9 3 1 2 6 l0_3 l3_9 l0_1 l1_2 l2_6 l6_9
private lemma o931 (g:Ctx):T g 0 3 9→F g 0 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 0 9 3 2 4 6 l0_3 l3_9 l0_2 l2_4 l4_6 l6_9
private lemma o932 (g:Ctx):T g 0 3 9→F g 0 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 0 9 3 2 5 6 l0_3 l3_9 l0_2 l2_5 l5_6 l6_9
private lemma o933 (g:Ctx):T g 0 4 9→F g 0 1 2→F g 1 2 3→F g 2 3 9→False:=j35 g 0 9 4 1 2 3 l0_4 l4_9 l0_1 l1_2 l2_3 l3_9
private lemma o934 (g:Ctx):T g 0 4 9→F g 0 1 2→F g 1 2 6→F g 2 6 9→False:=j35 g 0 9 4 1 2 6 l0_4 l4_9 l0_1 l1_2 l2_6 l6_9
private lemma o935 (g:Ctx):T g 0 1 9→T g 1 9 11→F g 0 7 8→F g 7 8 11→False:=j44 g 0 11 1 9 7 8 l0_1 l1_9 l9_11 l0_7 l7_8 l8_11
private lemma o936 (g:Ctx):T g 0 1 11→F g 0 2 3→F g 2 3 6→F g 3 6 11→False:=j35 g 0 11 1 2 3 6 l0_1 l1_11 l0_2 l2_3 l3_6 l6_11
private lemma o937 (g:Ctx):T g 0 1 11→F g 0 2 3→F g 2 3 9→F g 3 9 11→False:=j35 g 0 11 1 2 3 9 l0_1 l1_11 l0_2 l2_3 l3_9 l9_11
private lemma o938 (g:Ctx):T g 0 1 11→F g 0 2 5→F g 2 5 8→F g 5 8 11→False:=j35 g 0 11 1 2 5 8 l0_1 l1_11 l0_2 l2_5 l5_8 l8_11
private lemma o939 (g:Ctx):T g 0 1 11→F g 0 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 0 11 1 4 5 8 l0_1 l1_11 l0_4 l4_5 l5_8 l8_11
private lemma o940 (g:Ctx):T g 0 9 11→F g 0 1 2→F g 1 2 3→F g 2 3 11→False:=j35 g 0 11 9 1 2 3 l0_9 l9_11 l0_1 l1_2 l2_3 l3_11
private lemma o941 (g:Ctx):T g 0 9 11→F g 0 2 5→F g 2 5 6→F g 5 6 11→False:=j35 g 0 11 9 2 5 6 l0_9 l9_11 l0_2 l2_5 l5_6 l6_11
private lemma o942 (g:Ctx):T g 0 1 12→F g 0 2 3→F g 2 3 4→F g 3 4 12→False:=j35 g 0 12 1 2 3 4 l0_1 l1_12 l0_2 l2_3 l3_4 l4_12
private lemma o943 (g:Ctx):T g 0 1 12→F g 0 3 9→F g 3 9 11→F g 9 11 12→False:=j35 g 0 12 1 3 9 11 l0_1 l1_12 l0_3 l3_9 l9_11 l11_12
private lemma o944 (g:Ctx):T g 0 3 12→F g 0 1 2→F g 1 2 4→F g 2 4 12→False:=j35 g 0 12 3 1 2 4 l0_3 l3_12 l0_1 l1_2 l2_4 l4_12
private lemma o945 (g:Ctx):T g 0 4 12→F g 0 1 2→F g 1 2 3→F g 2 3 12→False:=j35 g 0 12 4 1 2 3 l0_4 l4_12 l0_1 l1_2 l2_3 l3_12
private lemma o946 (g:Ctx):T g 0 9 12→F g 0 1 2→F g 1 2 3→F g 2 3 12→False:=j35 g 0 12 9 1 2 3 l0_9 l9_12 l0_1 l1_2 l2_3 l3_12
private lemma o947 (g:Ctx):T g 0 9 12→F g 0 1 3→F g 1 3 6→F g 3 6 12→False:=j35 g 0 12 9 1 3 6 l0_9 l9_12 l0_1 l1_3 l3_6 l6_12
private lemma o948 (g:Ctx):T g 0 9 12→F g 0 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 0 12 9 4 9 11 l0_9 l9_12 l0_4 l4_9 l9_11 l11_12
private lemma o949 (g:Ctx):T g 0 11 12→F g 0 1 2→F g 1 2 3→F g 2 3 12→False:=j35 g 0 12 11 1 2 3 l0_11 l11_12 l0_1 l1_2 l2_3 l3_12
private lemma o950 (g:Ctx):T g 0 11 12→F g 0 1 3→F g 1 3 9→F g 3 9 12→False:=j35 g 0 12 11 1 3 9 l0_11 l11_12 l0_1 l1_3 l3_9 l9_12
private lemma o951 (g:Ctx):T g 0 11 12→F g 0 1 4→F g 1 4 9→F g 4 9 12→False:=j35 g 0 12 11 1 4 9 l0_11 l11_12 l0_1 l1_4 l4_9 l9_12
private lemma o952 (g:Ctx):T g 0 11 12→F g 0 2 3→F g 2 3 6→F g 3 6 12→False:=j35 g 0 12 11 2 3 6 l0_11 l11_12 l0_2 l2_3 l3_6 l6_12
private lemma o953 (g:Ctx):T g 0 11 12→F g 0 3 4→F g 3 4 9→F g 4 9 12→False:=j35 g 0 12 11 3 4 9 l0_11 l11_12 l0_3 l3_4 l4_9 l9_12
private lemma o954 (g:Ctx):T g 1 3 4→T g 3 4 6→F g 1 2 5→F g 2 5 6→False:=j44 g 1 6 3 4 2 5 l1_3 l3_4 l4_6 l1_2 l2_5 l5_6
private lemma o955 (g:Ctx):T g 1 2 5→T g 2 5 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 2 5 2 3 l1_2 l2_5 l5_7 l1_2 l2_3 l3_7
private lemma o956 (g:Ctx):T g 1 3 5→T g 3 5 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 3 5 2 3 l1_3 l3_5 l5_7 l1_2 l2_3 l3_7
private lemma o957 (g:Ctx):T g 1 3 5→T g 3 5 7→F g 1 2 4→F g 2 4 7→False:=j44 g 1 7 3 5 2 4 l1_3 l3_5 l5_7 l1_2 l2_4 l4_7
private lemma o958 (g:Ctx):T g 1 4 5→T g 4 5 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 4 5 2 3 l1_4 l4_5 l5_7 l1_2 l2_3 l3_7
private lemma o959 (g:Ctx):T g 1 4 5→T g 4 5 7→F g 1 2 4→F g 2 4 7→False:=j44 g 1 7 4 5 2 4 l1_4 l4_5 l5_7 l1_2 l2_4 l4_7
private lemma o960 (g:Ctx):T g 1 4 6→T g 4 6 7→F g 1 2 3→F g 2 3 7→False:=j44 g 1 7 4 6 2 3 l1_4 l4_6 l6_7 l1_2 l2_3 l3_7
private lemma o961 (g:Ctx):T g 1 5 7→F g 1 2 3→F g 2 3 4→F g 3 4 7→False:=j35 g 1 7 5 2 3 4 l1_5 l5_7 l1_2 l2_3 l3_4 l4_7
private lemma o962 (g:Ctx):T g 1 2 4→T g 2 4 9→F g 1 7 8→F g 7 8 9→False:=j44 g 1 9 2 4 7 8 l1_2 l2_4 l4_9 l1_7 l7_8 l8_9
private lemma o963 (g:Ctx):T g 1 2 9→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 1 9 2 2 5 6 l1_2 l2_9 l1_2 l2_5 l5_6 l6_9
private lemma o964 (g:Ctx):T g 1 3 9→F g 1 2 4→F g 2 4 6→F g 4 6 9→False:=j35 g 1 9 3 2 4 6 l1_3 l3_9 l1_2 l2_4 l4_6 l6_9
private lemma o965 (g:Ctx):T g 1 3 9→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 1 9 3 2 5 6 l1_3 l3_9 l1_2 l2_5 l5_6 l6_9
private lemma o966 (g:Ctx):T g 1 3 9→F g 1 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 1 9 3 5 7 8 l1_3 l3_9 l1_5 l5_7 l7_8 l8_9
private lemma o967 (g:Ctx):T g 1 4 9→F g 1 2 5→F g 2 5 6→F g 5 6 9→False:=j35 g 1 9 4 2 5 6 l1_4 l4_9 l1_2 l2_5 l5_6 l6_9
private lemma o968 (g:Ctx):T g 1 2 6→T g 2 6 11→F g 1 4 8→F g 4 8 11→False:=j44 g 1 11 2 6 4 8 l1_2 l2_6 l6_11 l1_4 l4_8 l8_11
private lemma o969 (g:Ctx):T g 1 3 5→T g 3 5 11→F g 1 2 7→F g 2 7 11→False:=j44 g 1 11 3 5 2 7 l1_3 l3_5 l5_11 l1_2 l2_7 l7_11
private lemma o970 (g:Ctx):T g 1 3 5→T g 3 5 11→F g 1 2 8→F g 2 8 11→False:=j44 g 1 11 3 5 2 8 l1_3 l3_5 l5_11 l1_2 l2_8 l8_11
private lemma o971 (g:Ctx):T g 1 3 5→T g 3 5 11→F g 1 7 8→F g 7 8 11→False:=j44 g 1 11 3 5 7 8 l1_3 l3_5 l5_11 l1_7 l7_8 l8_11
private lemma o972 (g:Ctx):T g 1 3 6→T g 3 6 11→F g 1 4 8→F g 4 8 11→False:=j44 g 1 11 3 6 4 8 l1_3 l3_6 l6_11 l1_4 l4_8 l8_11
private lemma o973 (g:Ctx):T g 1 3 9→T g 3 9 11→F g 1 7 8→F g 7 8 11→False:=j44 g 1 11 3 9 7 8 l1_3 l3_9 l9_11 l1_7 l7_8 l8_11
private lemma o974 (g:Ctx):T g 1 2 11→F g 1 2 3→F g 2 3 6→F g 3 6 11→False:=j35 g 1 11 2 2 3 6 l1_2 l2_11 l1_2 l2_3 l3_6 l6_11
private lemma o975 (g:Ctx):T g 1 3 11→F g 1 2 3→F g 2 3 9→F g 3 9 11→False:=j35 g 1 11 3 2 3 9 l1_3 l3_11 l1_2 l2_3 l3_9 l9_11
private lemma o976 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 4→F g 3 4 11→False:=j35 g 1 11 9 2 3 4 l1_9 l9_11 l1_2 l2_3 l3_4 l4_11
private lemma o977 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 7→F g 3 7 11→False:=j35 g 1 11 9 2 3 7 l1_9 l9_11 l1_2 l2_3 l3_7 l7_11
private lemma o978 (g:Ctx):T g 1 9 11→F g 1 2 3→F g 2 3 8→F g 3 8 11→False:=j35 g 1 11 9 2 3 8 l1_9 l9_11 l1_2 l2_3 l3_8 l8_11
private lemma o979 (g:Ctx):T g 1 9 11→F g 1 2 4→F g 2 4 8→F g 4 8 11→False:=j35 g 1 11 9 2 4 8 l1_9 l9_11 l1_2 l2_4 l4_8 l8_11
private lemma o980 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 6→F g 5 6 11→False:=j35 g 1 11 9 2 5 6 l1_9 l9_11 l1_2 l2_5 l5_6 l6_11
private lemma o981 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 8→F g 5 8 11→False:=j35 g 1 11 9 2 5 8 l1_9 l9_11 l1_2 l2_5 l5_8 l8_11
private lemma o982 (g:Ctx):T g 1 9 11→F g 1 2 5→F g 2 5 10→F g 5 10 11→False:=j35 g 1 11 9 2 5 10 l1_9 l9_11 l1_2 l2_5 l5_10 l10_11
private lemma o983 (g:Ctx):T g 1 9 11→F g 1 2 7→F g 2 7 8→F g 7 8 11→False:=j35 g 1 11 9 2 7 8 l1_9 l9_11 l1_2 l2_7 l7_8 l8_11
private lemma o984 (g:Ctx):T g 1 9 11→F g 1 3 5→F g 3 5 8→F g 5 8 11→False:=j35 g 1 11 9 3 5 8 l1_9 l9_11 l1_3 l3_5 l5_8 l8_11
private lemma o985 (g:Ctx):T g 1 9 11→F g 1 3 5→F g 3 5 10→F g 5 10 11→False:=j35 g 1 11 9 3 5 10 l1_9 l9_11 l1_3 l3_5 l5_10 l10_11
private lemma o986 (g:Ctx):T g 1 9 11→F g 1 3 7→F g 3 7 8→F g 7 8 11→False:=j35 g 1 11 9 3 7 8 l1_9 l9_11 l1_3 l3_7 l7_8 l8_11
private lemma o987 (g:Ctx):T g 1 9 11→F g 1 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 1 11 9 4 7 8 l1_9 l9_11 l1_4 l4_7 l7_8 l8_11
private lemma o988 (g:Ctx):T g 1 9 11→F g 1 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 1 11 9 5 7 8 l1_9 l9_11 l1_5 l5_7 l7_8 l8_11
private lemma o989 (g:Ctx):T g 1 3 12→F g 1 2 4→F g 2 4 9→F g 4 9 12→False:=j35 g 1 12 3 2 4 9 l1_3 l3_12 l1_2 l2_4 l4_9 l9_12
private lemma o990 (g:Ctx):T g 1 3 12→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 1 12 3 4 9 11 l1_3 l3_12 l1_4 l4_9 l9_11 l11_12
private lemma o991 (g:Ctx):T g 1 4 12→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 1 12 4 4 9 11 l1_4 l4_12 l1_4 l4_9 l9_11 l11_12
private lemma o992 (g:Ctx):T g 1 6 12→F g 1 2 5→F g 2 5 11→F g 5 11 12→False:=j35 g 1 12 6 2 5 11 l1_6 l6_12 l1_2 l2_5 l5_11 l11_12
private lemma o993 (g:Ctx):T g 1 9 12→F g 1 2 3→F g 2 3 4→F g 3 4 12→False:=j35 g 1 12 9 2 3 4 l1_9 l9_12 l1_2 l2_3 l3_4 l4_12
private lemma o994 (g:Ctx):T g 1 9 12→F g 1 2 5→F g 2 5 6→F g 5 6 12→False:=j35 g 1 12 9 2 5 6 l1_9 l9_12 l1_2 l2_5 l5_6 l6_12
private lemma o995 (g:Ctx):T g 1 9 12→F g 1 2 5→F g 2 5 11→F g 5 11 12→False:=j35 g 1 12 9 2 5 11 l1_9 l9_12 l1_2 l2_5 l5_11 l11_12
private lemma o996 (g:Ctx):T g 1 9 12→F g 1 2 6→F g 2 6 8→F g 6 8 12→False:=j35 g 1 12 9 2 6 8 l1_9 l9_12 l1_2 l2_6 l6_8 l8_12
private lemma o997 (g:Ctx):T g 1 9 12→F g 1 3 5→F g 3 5 11→F g 5 11 12→False:=j35 g 1 12 9 3 5 11 l1_9 l9_12 l1_3 l3_5 l5_11 l11_12
private lemma o998 (g:Ctx):T g 1 9 12→F g 1 4 5→F g 4 5 6→F g 5 6 12→False:=j35 g 1 12 9 4 5 6 l1_9 l9_12 l1_4 l4_5 l5_6 l6_12
private lemma o999 (g:Ctx):T g 1 9 12→F g 1 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 1 12 9 4 9 11 l1_9 l9_12 l1_4 l4_9 l9_11 l11_12
private lemma o1000 (g:Ctx):T g 1 11 12→F g 1 2 3→F g 2 3 6→F g 3 6 12→False:=j35 g 1 12 11 2 3 6 l1_11 l11_12 l1_2 l2_3 l3_6 l6_12
private lemma o1001 (g:Ctx):T g 1 11 12→F g 1 2 3→F g 2 3 9→F g 3 9 12→False:=j35 g 1 12 11 2 3 9 l1_11 l11_12 l1_2 l2_3 l3_9 l9_12
private lemma o1002 (g:Ctx):T g 1 11 12→F g 1 2 4→F g 2 4 6→F g 4 6 12→False:=j35 g 1 12 11 2 4 6 l1_11 l11_12 l1_2 l2_4 l4_6 l6_12
private lemma o1003 (g:Ctx):T g 1 11 12→F g 1 2 4→F g 2 4 8→F g 4 8 12→False:=j35 g 1 12 11 2 4 8 l1_11 l11_12 l1_2 l2_4 l4_8 l8_12
private lemma o1004 (g:Ctx):T g 1 11 12→F g 1 2 4→F g 2 4 9→F g 4 9 12→False:=j35 g 1 12 11 2 4 9 l1_11 l11_12 l1_2 l2_4 l4_9 l9_12
private lemma o1005 (g:Ctx):T g 1 11 12→F g 1 2 5→F g 2 5 6→F g 5 6 12→False:=j35 g 1 12 11 2 5 6 l1_11 l11_12 l1_2 l2_5 l5_6 l6_12
private lemma o1006 (g:Ctx):T g 1 11 12→F g 1 2 6→F g 2 6 8→F g 6 8 12→False:=j35 g 1 12 11 2 6 8 l1_11 l11_12 l1_2 l2_6 l6_8 l8_12
private lemma o1007 (g:Ctx):T g 1 11 12→F g 1 2 8→F g 2 8 10→F g 8 10 12→False:=j35 g 1 12 11 2 8 10 l1_11 l11_12 l1_2 l2_8 l8_10 l10_12
private lemma o1008 (g:Ctx):T g 1 11 12→F g 1 3 4→F g 3 4 9→F g 4 9 12→False:=j35 g 1 12 11 3 4 9 l1_11 l11_12 l1_3 l3_4 l4_9 l9_12
private lemma o1009 (g:Ctx):T g 1 11 12→F g 1 3 6→F g 3 6 8→F g 6 8 12→False:=j35 g 1 12 11 3 6 8 l1_11 l11_12 l1_3 l3_6 l6_8 l8_12
private lemma o1010 (g:Ctx):T g 1 11 12→F g 1 4 6→F g 4 6 8→F g 6 8 12→False:=j35 g 1 12 11 4 6 8 l1_11 l11_12 l1_4 l4_6 l6_8 l8_12
private lemma o1011 (g:Ctx):T g 1 11 12→F g 1 5 6→F g 5 6 10→F g 6 10 12→False:=j35 g 1 12 11 5 6 10 l1_11 l11_12 l1_5 l5_6 l6_10 l10_12
private lemma o1012 (g:Ctx):T g 1 12 13→F g 1 3 6→F g 3 6 8→F g 6 8 13→False:=j35 g 1 13 12 3 6 8 l1_12 l12_13 l1_3 l3_6 l6_8 l8_13
private lemma o1013 (g:Ctx):T g 1 12 13→F g 1 4 6→F g 4 6 8→F g 6 8 13→False:=j35 g 1 13 12 4 6 8 l1_12 l12_13 l1_4 l4_6 l6_8 l8_13
private lemma o1014 (g:Ctx):T g 2 3 4→T g 3 4 6→F g 2 4 5→F g 4 5 6→False:=j44 g 2 6 3 4 4 5 l2_3 l3_4 l4_6 l2_4 l4_5 l5_6
private lemma o1015 (g:Ctx):T g 2 3 4→T g 3 4 8→F g 2 5 6→F g 5 6 8→False:=j44 g 2 8 3 4 5 6 l2_3 l3_4 l4_8 l2_5 l5_6 l6_8
private lemma o1016 (g:Ctx):T g 2 3 4→T g 3 4 8→F g 2 5 7→F g 5 7 8→False:=j44 g 2 8 3 4 5 7 l2_3 l3_4 l4_8 l2_5 l5_7 l7_8
private lemma o1017 (g:Ctx):T g 2 3 5→T g 3 5 8→F g 2 4 7→F g 4 7 8→False:=j44 g 2 8 3 5 4 7 l2_3 l3_5 l5_8 l2_4 l4_7 l7_8
private lemma o1018 (g:Ctx):T g 2 3 5→T g 3 5 8→F g 2 5 7→F g 5 7 8→False:=j44 g 2 8 3 5 5 7 l2_3 l3_5 l5_8 l2_5 l5_7 l7_8
private lemma o1019 (g:Ctx):T g 2 3 6→T g 3 6 8→F g 2 4 7→F g 4 7 8→False:=j44 g 2 8 3 6 4 7 l2_3 l3_6 l6_8 l2_4 l4_7 l7_8
private lemma o1020 (g:Ctx):T g 2 3 4→T g 3 4 9→F g 2 5 6→F g 5 6 9→False:=j44 g 2 9 3 4 5 6 l2_3 l3_4 l4_9 l2_5 l5_6 l6_9
private lemma o1021 (g:Ctx):T g 2 3 5→T g 3 5 9→F g 2 5 6→F g 5 6 9→False:=j44 g 2 9 3 5 5 6 l2_3 l3_5 l5_9 l2_5 l5_6 l6_9
private lemma o1022 (g:Ctx):T g 2 3 9→F g 2 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 2 9 3 4 5 6 l2_3 l3_9 l2_4 l4_5 l5_6 l6_9
private lemma o1023 (g:Ctx):T g 2 3 9→F g 2 4 6→F g 4 6 8→F g 6 8 9→False:=j35 g 2 9 3 4 6 8 l2_3 l3_9 l2_4 l4_6 l6_8 l8_9
private lemma o1024 (g:Ctx):T g 2 3 9→F g 2 4 7→F g 4 7 8→F g 7 8 9→False:=j35 g 2 9 3 4 7 8 l2_3 l3_9 l2_4 l4_7 l7_8 l8_9
private lemma o1025 (g:Ctx):T g 2 3 9→F g 2 5 6→F g 5 6 8→F g 6 8 9→False:=j35 g 2 9 3 5 6 8 l2_3 l3_9 l2_5 l5_6 l6_8 l8_9
private lemma o1026 (g:Ctx):T g 2 3 9→F g 2 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 2 9 3 5 7 8 l2_3 l3_9 l2_5 l5_7 l7_8 l8_9
private lemma o1027 (g:Ctx):T g 2 3 9→F g 2 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 2 9 3 6 7 8 l2_3 l3_9 l2_6 l6_7 l7_8 l8_9
private lemma o1028 (g:Ctx):T g 2 4 9→F g 2 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 2 9 4 5 7 8 l2_4 l4_9 l2_5 l5_7 l7_8 l8_9
private lemma o1029 (g:Ctx):T g 2 3 5→T g 3 5 10→F g 2 4 7→F g 4 7 10→False:=j44 g 2 10 3 5 4 7 l2_3 l3_5 l5_10 l2_4 l4_7 l7_10
private lemma o1030 (g:Ctx):T g 2 3 6→T g 3 6 10→F g 2 5 8→F g 5 8 10→False:=j44 g 2 10 3 6 5 8 l2_3 l3_6 l6_10 l2_5 l5_8 l8_10
private lemma o1031 (g:Ctx):T g 2 4 5→T g 4 5 10→F g 2 5 6→F g 5 6 10→False:=j44 g 2 10 4 5 5 6 l2_4 l4_5 l5_10 l2_5 l5_6 l6_10
private lemma o1032 (g:Ctx):T g 2 4 6→T g 4 6 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 4 6 5 7 l2_4 l4_6 l6_10 l2_5 l5_7 l7_10
private lemma o1033 (g:Ctx):T g 2 4 8→T g 4 8 10→F g 2 5 6→F g 5 6 10→False:=j44 g 2 10 4 8 5 6 l2_4 l4_8 l8_10 l2_5 l5_6 l6_10
private lemma o1034 (g:Ctx):T g 2 6 8→T g 6 8 10→F g 2 4 7→F g 4 7 10→False:=j44 g 2 10 6 8 4 7 l2_6 l6_8 l8_10 l2_4 l4_7 l7_10
private lemma o1035 (g:Ctx):T g 2 6 8→T g 6 8 10→F g 2 5 7→F g 5 7 10→False:=j44 g 2 10 6 8 5 7 l2_6 l6_8 l8_10 l2_5 l5_7 l7_10
private lemma o1036 (g:Ctx):T g 2 3 4→T g 3 4 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 4 7 8 l2_3 l3_4 l4_11 l2_7 l7_8 l8_11
private lemma o1037 (g:Ctx):T g 2 3 5→T g 3 5 11→F g 2 4 7→F g 4 7 11→False:=j44 g 2 11 3 5 4 7 l2_3 l3_5 l5_11 l2_4 l4_7 l7_11
private lemma o1038 (g:Ctx):T g 2 3 5→T g 3 5 11→F g 2 4 8→F g 4 8 11→False:=j44 g 2 11 3 5 4 8 l2_3 l3_5 l5_11 l2_4 l4_8 l8_11
private lemma o1039 (g:Ctx):T g 2 3 5→T g 3 5 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 5 7 8 l2_3 l3_5 l5_11 l2_7 l7_8 l8_11
private lemma o1040 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 4 8→F g 4 8 11→False:=j44 g 2 11 3 6 4 8 l2_3 l3_6 l6_11 l2_4 l4_8 l8_11
private lemma o1041 (g:Ctx):T g 2 3 6→T g 3 6 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 6 7 8 l2_3 l3_6 l6_11 l2_7 l7_8 l8_11
private lemma o1042 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 4 8→F g 4 8 11→False:=j44 g 2 11 3 9 4 8 l2_3 l3_9 l9_11 l2_4 l4_8 l8_11
private lemma o1043 (g:Ctx):T g 2 3 9→T g 3 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 3 9 7 8 l2_3 l3_9 l9_11 l2_7 l7_8 l8_11
private lemma o1044 (g:Ctx):T g 2 4 5→T g 4 5 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 5 7 8 l2_4 l4_5 l5_11 l2_7 l7_8 l8_11
private lemma o1045 (g:Ctx):T g 2 4 5→T g 4 5 11→F g 2 8 10→F g 8 10 11→False:=j44 g 2 11 4 5 8 10 l2_4 l4_5 l5_11 l2_8 l8_10 l10_11
private lemma o1046 (g:Ctx):T g 2 4 6→T g 4 6 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 6 7 8 l2_4 l4_6 l6_11 l2_7 l7_8 l8_11
private lemma o1047 (g:Ctx):T g 2 4 9→T g 4 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 4 9 7 8 l2_4 l4_9 l9_11 l2_7 l7_8 l8_11
private lemma o1048 (g:Ctx):T g 2 6 9→T g 6 9 11→F g 2 7 8→F g 7 8 11→False:=j44 g 2 11 6 9 7 8 l2_6 l6_9 l9_11 l2_7 l7_8 l8_11
private lemma o1049 (g:Ctx):T g 2 3 11→F g 2 4 6→F g 4 6 10→F g 6 10 11→False:=j35 g 2 11 3 4 6 10 l2_3 l3_11 l2_4 l4_6 l6_10 l10_11
private lemma o1050 (g:Ctx):T g 2 3 11→F g 2 4 8→F g 4 8 10→F g 8 10 11→False:=j35 g 2 11 3 4 8 10 l2_3 l3_11 l2_4 l4_8 l8_10 l10_11
private lemma o1051 (g:Ctx):T g 2 3 11→F g 2 5 6→F g 5 6 8→F g 6 8 11→False:=j35 g 2 11 3 5 6 8 l2_3 l3_11 l2_5 l5_6 l6_8 l8_11
private lemma o1052 (g:Ctx):T g 2 3 11→F g 2 5 6→F g 5 6 10→F g 6 10 11→False:=j35 g 2 11 3 5 6 10 l2_3 l3_11 l2_5 l5_6 l6_10 l10_11
private lemma o1053 (g:Ctx):T g 2 3 11→F g 2 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 2 11 3 5 7 8 l2_3 l3_11 l2_5 l5_7 l7_8 l8_11
private lemma o1054 (g:Ctx):T g 2 3 11→F g 2 6 8→F g 6 8 10→F g 8 10 11→False:=j35 g 2 11 3 6 8 10 l2_3 l3_11 l2_6 l6_8 l8_10 l10_11
private lemma o1055 (g:Ctx):T g 2 9 11→F g 2 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 2 11 9 4 7 8 l2_9 l9_11 l2_4 l4_7 l7_8 l8_11
private lemma o1056 (g:Ctx):T g 2 9 11→F g 2 4 7→F g 4 7 10→F g 7 10 11→False:=j35 g 2 11 9 4 7 10 l2_9 l9_11 l2_4 l4_7 l7_10 l10_11
private lemma o1057 (g:Ctx):T g 2 9 11→F g 2 5 6→F g 5 6 8→F g 6 8 11→False:=j35 g 2 11 9 5 6 8 l2_9 l9_11 l2_5 l5_6 l6_8 l8_11
private lemma o1058 (g:Ctx):T g 2 9 11→F g 2 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 2 11 9 5 7 8 l2_9 l9_11 l2_5 l5_7 l7_8 l8_11
private lemma o1059 (g:Ctx):T g 2 3 8→T g 3 8 12→F g 2 5 10→F g 5 10 12→False:=j44 g 2 12 3 8 5 10 l2_3 l3_8 l8_12 l2_5 l5_10 l10_12
private lemma o1060 (g:Ctx):T g 2 3 10→T g 3 10 12→F g 2 6 8→F g 6 8 12→False:=j44 g 2 12 3 10 6 8 l2_3 l3_10 l10_12 l2_6 l6_8 l8_12
private lemma o1061 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 4 8→F g 4 8 12→False:=j44 g 2 12 3 11 4 8 l2_3 l3_11 l11_12 l2_4 l4_8 l8_12
private lemma o1062 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 5 6→F g 5 6 12→False:=j44 g 2 12 3 11 5 6 l2_3 l3_11 l11_12 l2_5 l5_6 l6_12
private lemma o1063 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 5 8→F g 5 8 12→False:=j44 g 2 12 3 11 5 8 l2_3 l3_11 l11_12 l2_5 l5_8 l8_12
private lemma o1064 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 6 8→F g 6 8 12→False:=j44 g 2 12 3 11 6 8 l2_3 l3_11 l11_12 l2_6 l6_8 l8_12
private lemma o1065 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 7 8→F g 7 8 12→False:=j44 g 2 12 3 11 7 8 l2_3 l3_11 l11_12 l2_7 l7_8 l8_12
private lemma o1066 (g:Ctx):T g 2 3 11→T g 3 11 12→F g 2 8 10→F g 8 10 12→False:=j44 g 2 12 3 11 8 10 l2_3 l3_11 l11_12 l2_8 l8_10 l10_12
private lemma o1067 (g:Ctx):T g 2 3 12→F g 2 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 2 12 3 4 9 11 l2_3 l3_12 l2_4 l4_9 l9_11 l11_12
private lemma o1068 (g:Ctx):T g 2 3 12→F g 2 5 6→F g 5 6 8→F g 6 8 12→False:=j35 g 2 12 3 5 6 8 l2_3 l3_12 l2_5 l5_6 l6_8 l8_12
private lemma o1069 (g:Ctx):T g 2 3 12→F g 2 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 2 12 3 5 6 9 l2_3 l3_12 l2_5 l5_6 l6_9 l9_12
private lemma o1070 (g:Ctx):T g 2 3 12→F g 2 5 6→F g 5 6 11→F g 6 11 12→False:=j35 g 2 12 3 5 6 11 l2_3 l3_12 l2_5 l5_6 l6_11 l11_12
private lemma o1071 (g:Ctx):T g 2 3 12→F g 2 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 2 12 3 7 8 11 l2_3 l3_12 l2_7 l7_8 l8_11 l11_12
private lemma o1072 (g:Ctx):T g 2 9 12→F g 2 5 6→F g 5 6 11→F g 6 11 12→False:=j35 g 2 12 9 5 6 11 l2_9 l9_12 l2_5 l5_6 l6_11 l11_12
private lemma o1073 (g:Ctx):T g 2 11 12→F g 2 4 6→F g 4 6 8→F g 6 8 12→False:=j35 g 2 12 11 4 6 8 l2_11 l11_12 l2_4 l4_6 l6_8 l8_12
private lemma o1074 (g:Ctx):T g 2 11 12→F g 2 5 6→F g 5 6 8→F g 6 8 12→False:=j35 g 2 12 11 5 6 8 l2_11 l11_12 l2_5 l5_6 l6_8 l8_12
private lemma o1075 (g:Ctx):T g 2 11 12→F g 2 5 6→F g 5 6 10→F g 6 10 12→False:=j35 g 2 12 11 5 6 10 l2_11 l11_12 l2_5 l5_6 l6_10 l10_12
private lemma o1076 (g:Ctx):T g 2 11 12→F g 2 5 8→F g 5 8 10→F g 8 10 12→False:=j35 g 2 12 11 5 8 10 l2_11 l11_12 l2_5 l5_8 l8_10 l10_12
private lemma o1077 (g:Ctx):T g 2 3 7→T g 3 7 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 3 7 4 10 l2_3 l3_7 l7_13 l2_4 l4_10 l10_13
private lemma o1078 (g:Ctx):T g 2 3 11→T g 3 11 13→F g 2 6 8→F g 6 8 13→False:=j44 g 2 13 3 11 6 8 l2_3 l3_11 l11_13 l2_6 l6_8 l8_13
private lemma o1079 (g:Ctx):T g 2 3 12→T g 3 12 13→F g 2 5 8→F g 5 8 13→False:=j44 g 2 13 3 12 5 8 l2_3 l3_12 l12_13 l2_5 l5_8 l8_13
private lemma o1080 (g:Ctx):T g 2 3 12→T g 3 12 13→F g 2 6 8→F g 6 8 13→False:=j44 g 2 13 3 12 6 8 l2_3 l3_12 l12_13 l2_6 l6_8 l8_13
private lemma o1081 (g:Ctx):T g 2 3 12→T g 3 12 13→F g 2 7 8→F g 7 8 13→False:=j44 g 2 13 3 12 7 8 l2_3 l3_12 l12_13 l2_7 l7_8 l8_13
private lemma o1082 (g:Ctx):T g 2 4 8→T g 4 8 13→F g 2 5 7→F g 5 7 13→False:=j44 g 2 13 4 8 5 7 l2_4 l4_8 l8_13 l2_5 l5_7 l7_13
private lemma o1083 (g:Ctx):T g 2 4 8→T g 4 8 13→F g 2 5 10→F g 5 10 13→False:=j44 g 2 13 4 8 5 10 l2_4 l4_8 l8_13 l2_5 l5_10 l10_13
private lemma o1084 (g:Ctx):T g 2 4 12→T g 4 12 13→F g 2 6 8→F g 6 8 13→False:=j44 g 2 13 4 12 6 8 l2_4 l4_12 l12_13 l2_6 l6_8 l8_13
private lemma o1085 (g:Ctx):T g 2 5 11→T g 5 11 13→F g 2 4 8→F g 4 8 13→False:=j44 g 2 13 5 11 4 8 l2_5 l5_11 l11_13 l2_4 l4_8 l8_13
private lemma o1086 (g:Ctx):T g 2 5 11→T g 5 11 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 5 11 4 10 l2_5 l5_11 l11_13 l2_4 l4_10 l10_13
private lemma o1087 (g:Ctx):T g 2 5 11→T g 5 11 13→F g 2 7 10→F g 7 10 13→False:=j44 g 2 13 5 11 7 10 l2_5 l5_11 l11_13 l2_7 l7_10 l10_13
private lemma o1088 (g:Ctx):T g 2 6 8→T g 6 8 13→F g 2 4 7→F g 4 7 13→False:=j44 g 2 13 6 8 4 7 l2_6 l6_8 l8_13 l2_4 l4_7 l7_13
private lemma o1089 (g:Ctx):T g 2 6 8→T g 6 8 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 6 8 4 10 l2_6 l6_8 l8_13 l2_4 l4_10 l10_13
private lemma o1090 (g:Ctx):T g 2 7 8→T g 7 8 13→F g 2 4 10→F g 4 10 13→False:=j44 g 2 13 7 8 4 10 l2_7 l7_8 l8_13 l2_4 l4_10 l10_13
private lemma o1091 (g:Ctx):T g 2 8 10→T g 8 10 13→F g 2 5 7→F g 5 7 13→False:=j44 g 2 13 8 10 5 7 l2_8 l8_10 l10_13 l2_5 l5_7 l7_13
private lemma o1092 (g:Ctx):T g 2 3 13→F g 2 4 9→F g 4 9 11→F g 9 11 13→False:=j35 g 2 13 3 4 9 11 l2_3 l3_13 l2_4 l4_9 l9_11 l11_13
private lemma o1093 (g:Ctx):T g 2 12 13→F g 2 5 6→F g 5 6 11→F g 6 11 13→False:=j35 g 2 13 12 5 6 11 l2_12 l12_13 l2_5 l5_6 l6_11 l11_13
private lemma o1094 (g:Ctx):T g 2 3 14→F g 2 4 6→F g 4 6 9→F g 6 9 14→False:=j35 g 2 14 3 4 6 9 l2_3 l3_14 l2_4 l4_6 l6_9 l9_14
private lemma o1095 (g:Ctx):T g 2 3 14→F g 2 4 9→F g 4 9 11→F g 9 11 14→False:=j35 g 2 14 3 4 9 11 l2_3 l3_14 l2_4 l4_9 l9_11 l11_14
private lemma o1096 (g:Ctx):T g 2 3 14→F g 2 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 2 14 3 5 6 9 l2_3 l3_14 l2_5 l5_6 l6_9 l9_14
private lemma o1097 (g:Ctx):T g 2 3 14→F g 2 5 6→F g 5 6 12→F g 6 12 14→False:=j35 g 2 14 3 5 6 12 l2_3 l3_14 l2_5 l5_6 l6_12 l12_14
private lemma o1098 (g:Ctx):T g 2 3 14→F g 2 6 8→F g 6 8 12→F g 8 12 14→False:=j35 g 2 14 3 6 8 12 l2_3 l3_14 l2_6 l6_8 l8_12 l12_14
private lemma o1099 (g:Ctx):T g 2 3 14→F g 2 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 2 14 3 6 11 13 l2_3 l3_14 l2_6 l6_11 l11_13 l13_14
private lemma o1100 (g:Ctx):T g 2 9 14→F g 2 5 6→F g 5 6 12→F g 6 12 14→False:=j35 g 2 14 9 5 6 12 l2_9 l9_14 l2_5 l5_6 l6_12 l12_14
private lemma o1101 (g:Ctx):T g 3 4 9→F g 3 5 6→F g 5 6 8→F g 6 8 9→False:=j35 g 3 9 4 5 6 8 l3_4 l4_9 l3_5 l5_6 l6_8 l8_9
private lemma o1102 (g:Ctx):T g 3 4 9→F g 3 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 3 9 4 5 7 8 l3_4 l4_9 l3_5 l5_7 l7_8 l8_9
private lemma o1103 (g:Ctx):T g 3 4 9→F g 3 6 7→F g 6 7 8→F g 7 8 9→False:=j35 g 3 9 4 6 7 8 l3_4 l4_9 l3_6 l6_7 l7_8 l8_9
private lemma o1104 (g:Ctx):T g 3 6 9→F g 3 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 3 9 6 4 5 6 l3_6 l6_9 l3_4 l4_5 l5_6 l6_9
private lemma o1105 (g:Ctx):T g 3 8 9→F g 3 4 5→F g 4 5 6→F g 5 6 9→False:=j35 g 3 9 8 4 5 6 l3_8 l8_9 l3_4 l4_5 l5_6 l6_9
private lemma o1106 (g:Ctx):T g 3 6 8→T g 6 8 10→F g 3 4 5→F g 4 5 10→False:=j44 g 3 10 6 8 4 5 l3_6 l6_8 l8_10 l3_4 l4_5 l5_10
private lemma o1107 (g:Ctx):T g 3 6 8→T g 6 8 10→F g 3 5 7→F g 5 7 10→False:=j44 g 3 10 6 8 5 7 l3_6 l6_8 l8_10 l3_5 l5_7 l7_10
private lemma o1108 (g:Ctx):T g 3 4 5→T g 4 5 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 5 7 8 l3_4 l4_5 l5_11 l3_7 l7_8 l8_11
private lemma o1109 (g:Ctx):T g 3 4 6→T g 4 6 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 6 5 8 l3_4 l4_6 l6_11 l3_5 l5_8 l8_11
private lemma o1110 (g:Ctx):T g 3 4 6→T g 4 6 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 6 7 8 l3_4 l4_6 l6_11 l3_7 l7_8 l8_11
private lemma o1111 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 8→F g 5 8 11→False:=j44 g 3 11 4 9 5 8 l3_4 l4_9 l9_11 l3_5 l5_8 l8_11
private lemma o1112 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 5 10→F g 5 10 11→False:=j44 g 3 11 4 9 5 10 l3_4 l4_9 l9_11 l3_5 l5_10 l10_11
private lemma o1113 (g:Ctx):T g 3 4 9→T g 4 9 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 4 9 7 8 l3_4 l4_9 l9_11 l3_7 l7_8 l8_11
private lemma o1114 (g:Ctx):T g 3 5 6→T g 5 6 11→F g 3 4 8→F g 4 8 11→False:=j44 g 3 11 5 6 4 8 l3_5 l5_6 l6_11 l3_4 l4_8 l8_11
private lemma o1115 (g:Ctx):T g 3 5 6→T g 5 6 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 5 6 7 8 l3_5 l5_6 l6_11 l3_7 l7_8 l8_11
private lemma o1116 (g:Ctx):T g 3 5 6→T g 5 6 11→F g 3 8 10→F g 8 10 11→False:=j44 g 3 11 5 6 8 10 l3_5 l5_6 l6_11 l3_8 l8_10 l10_11
private lemma o1117 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 8→F g 4 8 11→False:=j44 g 3 11 6 9 4 8 l3_6 l6_9 l9_11 l3_4 l4_8 l8_11
private lemma o1118 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 4 9→F g 4 9 11→False:=j44 g 3 11 6 9 4 9 l3_6 l6_9 l9_11 l3_4 l4_9 l9_11
private lemma o1119 (g:Ctx):T g 3 6 9→T g 6 9 11→F g 3 7 8→F g 7 8 11→False:=j44 g 3 11 6 9 7 8 l3_6 l6_9 l9_11 l3_7 l7_8 l8_11
private lemma o1120 (g:Ctx):T g 3 4 11→F g 3 5 6→F g 5 6 10→F g 6 10 11→False:=j35 g 3 11 4 5 6 10 l3_4 l4_11 l3_5 l5_6 l6_10 l10_11
private lemma o1121 (g:Ctx):T g 3 4 11→F g 3 5 8→F g 5 8 10→F g 8 10 11→False:=j35 g 3 11 4 5 8 10 l3_4 l4_11 l3_5 l5_8 l8_10 l10_11
private lemma o1122 (g:Ctx):T g 3 4 11→F g 3 6 8→F g 6 8 10→F g 8 10 11→False:=j35 g 3 11 4 6 8 10 l3_4 l4_11 l3_6 l6_8 l8_10 l10_11
private lemma o1123 (g:Ctx):T g 3 5 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 5 4 7 8 l3_5 l5_11 l3_4 l4_7 l7_8 l8_11
private lemma o1124 (g:Ctx):T g 3 6 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 6 4 7 8 l3_6 l6_11 l3_4 l4_7 l7_8 l8_11
private lemma o1125 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 6→F g 5 6 11→False:=j35 g 3 11 9 4 5 6 l3_9 l9_11 l3_4 l4_5 l5_6 l6_11
private lemma o1126 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 8→F g 5 8 11→False:=j35 g 3 11 9 4 5 8 l3_9 l9_11 l3_4 l4_5 l5_8 l8_11
private lemma o1127 (g:Ctx):T g 3 9 11→F g 3 4 5→F g 4 5 10→F g 5 10 11→False:=j35 g 3 11 9 4 5 10 l3_9 l9_11 l3_4 l4_5 l5_10 l10_11
private lemma o1128 (g:Ctx):T g 3 9 11→F g 3 4 6→F g 4 6 8→F g 6 8 11→False:=j35 g 3 11 9 4 6 8 l3_9 l9_11 l3_4 l4_6 l6_8 l8_11
private lemma o1129 (g:Ctx):T g 3 9 11→F g 3 4 7→F g 4 7 8→F g 7 8 11→False:=j35 g 3 11 9 4 7 8 l3_9 l9_11 l3_4 l4_7 l7_8 l8_11
private lemma o1130 (g:Ctx):T g 3 9 11→F g 3 4 7→F g 4 7 10→F g 7 10 11→False:=j35 g 3 11 9 4 7 10 l3_9 l9_11 l3_4 l4_7 l7_10 l10_11
private lemma o1131 (g:Ctx):T g 3 9 11→F g 3 4 8→F g 4 8 10→F g 8 10 11→False:=j35 g 3 11 9 4 8 10 l3_9 l9_11 l3_4 l4_8 l8_10 l10_11
private lemma o1132 (g:Ctx):T g 3 9 11→F g 3 5 6→F g 5 6 8→F g 6 8 11→False:=j35 g 3 11 9 5 6 8 l3_9 l9_11 l3_5 l5_6 l6_8 l8_11
private lemma o1133 (g:Ctx):T g 3 9 11→F g 3 5 6→F g 5 6 10→F g 6 10 11→False:=j35 g 3 11 9 5 6 10 l3_9 l9_11 l3_5 l5_6 l6_10 l10_11
private lemma o1134 (g:Ctx):T g 3 9 11→F g 3 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 3 11 9 5 7 8 l3_9 l9_11 l3_5 l5_7 l7_8 l8_11
private lemma o1135 (g:Ctx):T g 3 9 11→F g 3 5 8→F g 5 8 10→F g 8 10 11→False:=j35 g 3 11 9 5 8 10 l3_9 l9_11 l3_5 l5_8 l8_10 l10_11
private lemma o1136 (g:Ctx):T g 3 9 11→F g 3 5 9→F g 5 9 10→F g 9 10 11→False:=j35 g 3 11 9 5 9 10 l3_9 l9_11 l3_5 l5_9 l9_10 l10_11
private lemma o1137 (g:Ctx):T g 3 9 11→F g 3 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 3 11 9 6 7 8 l3_9 l9_11 l3_6 l6_7 l7_8 l8_11
private lemma o1138 (g:Ctx):T g 3 9 11→F g 3 6 8→F g 6 8 10→F g 8 10 11→False:=j35 g 3 11 9 6 8 10 l3_9 l9_11 l3_6 l6_8 l8_10 l10_11
private lemma o1139 (g:Ctx):T g 3 9 11→F g 3 7 8→F g 7 8 9→F g 8 9 11→False:=j35 g 3 11 9 7 8 9 l3_9 l9_11 l3_7 l7_8 l8_9 l9_11
private lemma o1140 (g:Ctx):T g 3 4 8→T g 4 8 12→F g 3 5 10→F g 5 10 12→False:=j44 g 3 12 4 8 5 10 l3_4 l4_8 l8_12 l3_5 l5_10 l10_12
private lemma o1141 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 5 11→F g 5 11 12→False:=j44 g 3 12 4 9 5 11 l3_4 l4_9 l9_12 l3_5 l5_11 l11_12
private lemma o1142 (g:Ctx):T g 3 4 9→T g 4 9 12→F g 3 6 8→F g 6 8 12→False:=j44 g 3 12 4 9 6 8 l3_4 l4_9 l9_12 l3_6 l6_8 l8_12
private lemma o1143 (g:Ctx):T g 3 4 10→T g 4 10 12→F g 3 6 8→F g 6 8 12→False:=j44 g 3 12 4 10 6 8 l3_4 l4_10 l10_12 l3_6 l6_8 l8_12
private lemma o1144 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 5 8→F g 5 8 12→False:=j44 g 3 12 4 11 5 8 l3_4 l4_11 l11_12 l3_5 l5_8 l8_12
private lemma o1145 (g:Ctx):T g 3 4 11→T g 4 11 12→F g 3 6 8→F g 6 8 12→False:=j44 g 3 12 4 11 6 8 l3_4 l4_11 l11_12 l3_6 l6_8 l8_12
private lemma o1146 (g:Ctx):T g 3 6 10→T g 6 10 12→F g 3 4 5→F g 4 5 12→False:=j44 g 3 12 6 10 4 5 l3_6 l6_10 l10_12 l3_4 l4_5 l5_12
private lemma o1147 (g:Ctx):T g 3 6 10→T g 6 10 12→F g 3 4 7→F g 4 7 12→False:=j44 g 3 12 6 10 4 7 l3_6 l6_10 l10_12 l3_4 l4_7 l7_12
private lemma o1148 (g:Ctx):T g 3 6 10→T g 6 10 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 6 10 5 7 l3_6 l6_10 l10_12 l3_5 l5_7 l7_12
private lemma o1149 (g:Ctx):T g 3 9 10→T g 9 10 12→F g 3 5 7→F g 5 7 12→False:=j44 g 3 12 9 10 5 7 l3_9 l9_10 l10_12 l3_5 l5_7 l7_12
private lemma o1150 (g:Ctx):T g 3 9 10→T g 9 10 12→F g 3 6 8→F g 6 8 12→False:=j44 g 3 12 9 10 6 8 l3_9 l9_10 l10_12 l3_6 l6_8 l8_12
private lemma o1151 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 5 6→F g 5 6 12→False:=j44 g 3 12 9 11 5 6 l3_9 l9_11 l11_12 l3_5 l5_6 l6_12
private lemma o1152 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 5 8→F g 5 8 12→False:=j44 g 3 12 9 11 5 8 l3_9 l9_11 l11_12 l3_5 l5_8 l8_12
private lemma o1153 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 6 8→F g 6 8 12→False:=j44 g 3 12 9 11 6 8 l3_9 l9_11 l11_12 l3_6 l6_8 l8_12
private lemma o1154 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 7 8→F g 7 8 12→False:=j44 g 3 12 9 11 7 8 l3_9 l9_11 l11_12 l3_7 l7_8 l8_12
private lemma o1155 (g:Ctx):T g 3 9 11→T g 9 11 12→F g 3 8 10→F g 8 10 12→False:=j44 g 3 12 9 11 8 10 l3_9 l9_11 l11_12 l3_8 l8_10 l10_12
private lemma o1156 (g:Ctx):T g 3 4 12→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 3 12 4 4 9 11 l3_4 l4_12 l3_4 l4_9 l9_11 l11_12
private lemma o1157 (g:Ctx):T g 3 4 12→F g 3 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 3 12 4 5 6 9 l3_4 l4_12 l3_5 l5_6 l6_9 l9_12
private lemma o1158 (g:Ctx):T g 3 4 12→F g 3 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 3 12 4 7 8 11 l3_4 l4_12 l3_7 l7_8 l8_11 l11_12
private lemma o1159 (g:Ctx):T g 3 9 12→F g 3 4 5→F g 4 5 6→F g 5 6 12→False:=j35 g 3 12 9 4 5 6 l3_9 l9_12 l3_4 l4_5 l5_6 l6_12
private lemma o1160 (g:Ctx):T g 3 9 12→F g 3 4 5→F g 4 5 11→F g 5 11 12→False:=j35 g 3 12 9 4 5 11 l3_9 l9_12 l3_4 l4_5 l5_11 l11_12
private lemma o1161 (g:Ctx):T g 3 9 12→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 3 12 9 4 9 11 l3_9 l9_12 l3_4 l4_9 l9_11 l11_12
private lemma o1162 (g:Ctx):T g 3 9 12→F g 3 5 6→F g 5 6 9→F g 6 9 12→False:=j35 g 3 12 9 5 6 9 l3_9 l9_12 l3_5 l5_6 l6_9 l9_12
private lemma o1163 (g:Ctx):T g 3 9 12→F g 3 5 6→F g 5 6 11→F g 6 11 12→False:=j35 g 3 12 9 5 6 11 l3_9 l9_12 l3_5 l5_6 l6_11 l11_12
private lemma o1164 (g:Ctx):T g 3 11 12→F g 3 4 5→F g 4 5 6→F g 5 6 12→False:=j35 g 3 12 11 4 5 6 l3_11 l11_12 l3_4 l4_5 l5_6 l6_12
private lemma o1165 (g:Ctx):T g 3 11 12→F g 3 4 6→F g 4 6 8→F g 6 8 12→False:=j35 g 3 12 11 4 6 8 l3_11 l11_12 l3_4 l4_6 l6_8 l8_12
private lemma o1166 (g:Ctx):T g 3 11 12→F g 3 4 6→F g 4 6 10→F g 6 10 12→False:=j35 g 3 12 11 4 6 10 l3_11 l11_12 l3_4 l4_6 l6_10 l10_12
private lemma o1167 (g:Ctx):T g 3 11 12→F g 3 4 8→F g 4 8 10→F g 8 10 12→False:=j35 g 3 12 11 4 8 10 l3_11 l11_12 l3_4 l4_8 l8_10 l10_12
private lemma o1168 (g:Ctx):T g 3 11 12→F g 3 4 9→F g 4 9 11→F g 9 11 12→False:=j35 g 3 12 11 4 9 11 l3_11 l11_12 l3_4 l4_9 l9_11 l11_12
private lemma o1169 (g:Ctx):T g 3 11 12→F g 3 6 8→F g 6 8 10→F g 8 10 12→False:=j35 g 3 12 11 6 8 10 l3_11 l11_12 l3_6 l6_8 l8_10 l10_12
private lemma o1170 (g:Ctx):T g 3 4 12→T g 4 12 13→F g 3 5 8→F g 5 8 13→False:=j44 g 3 13 4 12 5 8 l3_4 l4_12 l12_13 l3_5 l5_8 l8_13
private lemma o1171 (g:Ctx):T g 3 4 12→T g 4 12 13→F g 3 6 8→F g 6 8 13→False:=j44 g 3 13 4 12 6 8 l3_4 l4_12 l12_13 l3_6 l6_8 l8_13
private lemma o1172 (g:Ctx):T g 3 6 8→T g 6 8 13→F g 3 4 6→F g 4 6 13→False:=j44 g 3 13 6 8 4 6 l3_6 l6_8 l8_13 l3_4 l4_6 l6_13
private lemma o1173 (g:Ctx):T g 3 6 8→T g 6 8 13→F g 3 5 7→F g 5 7 13→False:=j44 g 3 13 6 8 5 7 l3_6 l6_8 l8_13 l3_5 l5_7 l7_13
private lemma o1174 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 4 5→F g 4 5 13→False:=j44 g 3 13 6 12 4 5 l3_6 l6_12 l12_13 l3_4 l4_5 l5_13
private lemma o1175 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 4 6→F g 4 6 13→False:=j44 g 3 13 6 12 4 6 l3_6 l6_12 l12_13 l3_4 l4_6 l6_13
private lemma o1176 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 4 7→F g 4 7 13→False:=j44 g 3 13 6 12 4 7 l3_6 l6_12 l12_13 l3_4 l4_7 l7_13
private lemma o1177 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 5 6→F g 5 6 13→False:=j44 g 3 13 6 12 5 6 l3_6 l6_12 l12_13 l3_5 l5_6 l6_13
private lemma o1178 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 5 7→F g 5 7 13→False:=j44 g 3 13 6 12 5 7 l3_6 l6_12 l12_13 l3_5 l5_7 l7_13
private lemma o1179 (g:Ctx):T g 3 6 12→T g 6 12 13→F g 3 5 10→F g 5 10 13→False:=j44 g 3 13 6 12 5 10 l3_6 l6_12 l12_13 l3_5 l5_10 l10_13
private lemma o1180 (g:Ctx):T g 3 9 11→T g 9 11 13→F g 3 7 8→F g 7 8 13→False:=j44 g 3 13 9 11 7 8 l3_9 l9_11 l11_13 l3_7 l7_8 l8_13
private lemma o1181 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 4 5→F g 4 5 13→False:=j44 g 3 13 9 12 4 5 l3_9 l9_12 l12_13 l3_4 l4_5 l5_13
private lemma o1182 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 4 6→F g 4 6 13→False:=j44 g 3 13 9 12 4 6 l3_9 l9_12 l12_13 l3_4 l4_6 l6_13
private lemma o1183 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 5 6→F g 5 6 13→False:=j44 g 3 13 9 12 5 6 l3_9 l9_12 l12_13 l3_5 l5_6 l6_13
private lemma o1184 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 5 7→F g 5 7 13→False:=j44 g 3 13 9 12 5 7 l3_9 l9_12 l12_13 l3_5 l5_7 l7_13
private lemma o1185 (g:Ctx):T g 3 9 12→T g 9 12 13→F g 3 6 8→F g 6 8 13→False:=j44 g 3 13 9 12 6 8 l3_9 l9_12 l12_13 l3_6 l6_8 l8_13
private lemma o1186 (g:Ctx):T g 3 4 13→F g 3 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 3 13 4 7 8 11 l3_4 l4_13 l3_7 l7_8 l8_11 l11_13
private lemma o1187 (g:Ctx):T g 3 9 13→F g 3 4 5→F g 4 5 6→F g 5 6 13→False:=j35 g 3 13 9 4 5 6 l3_9 l9_13 l3_4 l4_5 l5_6 l6_13
private lemma o1188 (g:Ctx):T g 3 9 13→F g 3 4 5→F g 4 5 11→F g 5 11 13→False:=j35 g 3 13 9 4 5 11 l3_9 l9_13 l3_4 l4_5 l5_11 l11_13
private lemma o1189 (g:Ctx):T g 3 9 13→F g 3 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 3 13 9 7 8 11 l3_9 l9_13 l3_7 l7_8 l8_11 l11_13
private lemma o1190 (g:Ctx):T g 3 12 13→F g 3 4 6→F g 4 6 8→F g 6 8 13→False:=j35 g 3 13 12 4 6 8 l3_12 l12_13 l3_4 l4_6 l6_8 l8_13
private lemma o1191 (g:Ctx):T g 3 12 13→F g 3 4 9→F g 4 9 11→F g 9 11 13→False:=j35 g 3 13 12 4 9 11 l3_12 l12_13 l3_4 l4_9 l9_11 l11_13
private lemma o1192 (g:Ctx):T g 3 12 13→F g 3 5 6→F g 5 6 9→F g 6 9 13→False:=j35 g 3 13 12 5 6 9 l3_12 l12_13 l3_5 l5_6 l6_9 l9_13
private lemma o1193 (g:Ctx):T g 3 12 13→F g 3 5 6→F g 5 6 10→F g 6 10 13→False:=j35 g 3 13 12 5 6 10 l3_12 l12_13 l3_5 l5_6 l6_10 l10_13
private lemma o1194 (g:Ctx):T g 3 12 13→F g 3 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 3 13 12 7 8 11 l3_12 l12_13 l3_7 l7_8 l8_11 l11_13
private lemma o1195 (g:Ctx):T g 3 4 9→T g 4 9 14→F g 3 9 11→F g 9 11 14→False:=j44 g 3 14 4 9 9 11 l3_4 l4_9 l9_14 l3_9 l9_11 l11_14
private lemma o1196 (g:Ctx):T g 3 4 14→F g 3 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 3 14 4 5 6 9 l3_4 l4_14 l3_5 l5_6 l6_9 l9_14
private lemma o1197 (g:Ctx):T g 3 4 14→F g 3 5 9→F g 5 9 11→F g 9 11 14→False:=j35 g 3 14 4 5 9 11 l3_4 l4_14 l3_5 l5_9 l9_11 l11_14
private lemma o1198 (g:Ctx):T g 3 4 14→F g 3 7 8→F g 7 8 9→F g 8 9 14→False:=j35 g 3 14 4 7 8 9 l3_4 l4_14 l3_7 l7_8 l8_9 l9_14
private lemma o1199 (g:Ctx):T g 3 4 14→F g 3 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 3 14 4 7 8 11 l3_4 l4_14 l3_7 l7_8 l8_11 l11_14
private lemma o1200 (g:Ctx):T g 3 4 14→F g 3 7 10→F g 7 10 11→F g 10 11 14→False:=j35 g 3 14 4 7 10 11 l3_4 l4_14 l3_7 l7_10 l10_11 l11_14
private lemma o1201 (g:Ctx):T g 3 4 14→F g 3 9 11→F g 9 11 12→F g 11 12 14→False:=j35 g 3 14 4 9 11 12 l3_4 l4_14 l3_9 l9_11 l11_12 l12_14
private lemma o1202 (g:Ctx):T g 3 4 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 4 9 11 13 l3_4 l4_14 l3_9 l9_11 l11_13 l13_14
private lemma o1203 (g:Ctx):T g 3 4 14→F g 3 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 3 14 4 11 12 13 l3_4 l4_14 l3_11 l11_12 l12_13 l13_14
private lemma o1204 (g:Ctx):T g 3 6 14→F g 3 5 11→F g 5 11 13→F g 11 13 14→False:=j35 g 3 14 6 5 11 13 l3_6 l6_14 l3_5 l5_11 l11_13 l13_14
private lemma o1205 (g:Ctx):T g 3 9 14→F g 3 4 5→F g 4 5 6→F g 5 6 14→False:=j35 g 3 14 9 4 5 6 l3_9 l9_14 l3_4 l4_5 l5_6 l6_14
private lemma o1206 (g:Ctx):T g 3 9 14→F g 3 4 5→F g 4 5 12→F g 5 12 14→False:=j35 g 3 14 9 4 5 12 l3_9 l9_14 l3_4 l4_5 l5_12 l12_14
private lemma o1207 (g:Ctx):T g 3 9 14→F g 3 5 6→F g 5 6 9→F g 6 9 14→False:=j35 g 3 14 9 5 6 9 l3_9 l9_14 l3_5 l5_6 l6_9 l9_14
private lemma o1208 (g:Ctx):T g 3 9 14→F g 3 5 6→F g 5 6 12→F g 6 12 14→False:=j35 g 3 14 9 5 6 12 l3_9 l9_14 l3_5 l5_6 l6_12 l12_14
private lemma o1209 (g:Ctx):T g 3 9 14→F g 3 5 6→F g 5 6 13→F g 6 13 14→False:=j35 g 3 14 9 5 6 13 l3_9 l9_14 l3_5 l5_6 l6_13 l13_14
private lemma o1210 (g:Ctx):T g 3 9 14→F g 3 5 11→F g 5 11 12→F g 11 12 14→False:=j35 g 3 14 9 5 11 12 l3_9 l9_14 l3_5 l5_11 l11_12 l12_14
private lemma o1211 (g:Ctx):T g 3 9 14→F g 3 5 11→F g 5 11 13→F g 11 13 14→False:=j35 g 3 14 9 5 11 13 l3_9 l9_14 l3_5 l5_11 l11_13 l13_14
private lemma o1212 (g:Ctx):T g 3 9 14→F g 3 6 10→F g 6 10 13→F g 10 13 14→False:=j35 g 3 14 9 6 10 13 l3_9 l9_14 l3_6 l6_10 l10_13 l13_14
private lemma o1213 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 3 14 9 6 11 12 l3_9 l9_14 l3_6 l6_11 l11_12 l12_14
private lemma o1214 (g:Ctx):T g 3 9 14→F g 3 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 3 14 9 6 11 13 l3_9 l9_14 l3_6 l6_11 l11_13 l13_14
private lemma o1215 (g:Ctx):T g 3 9 14→F g 3 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 3 14 9 7 8 11 l3_9 l9_14 l3_7 l7_8 l8_11 l11_14
private lemma o1216 (g:Ctx):T g 3 9 14→F g 3 7 10→F g 7 10 11→F g 10 11 14→False:=j35 g 3 14 9 7 10 11 l3_9 l9_14 l3_7 l7_10 l10_11 l11_14
private lemma o1217 (g:Ctx):T g 3 9 14→F g 3 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 3 14 9 8 12 13 l3_9 l9_14 l3_8 l8_12 l12_13 l13_14
private lemma o1218 (g:Ctx):T g 3 9 14→F g 3 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 3 14 9 11 12 13 l3_9 l9_14 l3_11 l11_12 l12_13 l13_14
private lemma o1219 (g:Ctx):T g 3 11 14→F g 3 4 8→F g 4 8 13→F g 8 13 14→False:=j35 g 3 14 11 4 8 13 l3_11 l11_14 l3_4 l4_8 l8_13 l13_14
private lemma o1220 (g:Ctx):T g 3 11 14→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=j35 g 3 14 11 4 9 11 l3_11 l11_14 l3_4 l4_9 l9_11 l11_14
private lemma o1221 (g:Ctx):T g 3 11 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 11 9 11 13 l3_11 l11_14 l3_9 l9_11 l11_13 l13_14
private lemma o1222 (g:Ctx):T g 3 11 14→F g 3 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 3 14 11 10 12 13 l3_11 l11_14 l3_10 l10_12 l12_13 l13_14
private lemma o1223 (g:Ctx):T g 3 12 14→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=j35 g 3 14 12 4 9 11 l3_12 l12_14 l3_4 l4_9 l9_11 l11_14
private lemma o1224 (g:Ctx):T g 3 12 14→F g 3 5 6→F g 5 6 11→F g 6 11 14→False:=j35 g 3 14 12 5 6 11 l3_12 l12_14 l3_5 l5_6 l6_11 l11_14
private lemma o1225 (g:Ctx):T g 3 12 14→F g 3 9 11→F g 9 11 13→F g 11 13 14→False:=j35 g 3 14 12 9 11 13 l3_12 l12_14 l3_9 l9_11 l11_13 l13_14
private lemma o1226 (g:Ctx):T g 3 13 14→F g 3 4 9→F g 4 9 11→F g 9 11 14→False:=j35 g 3 14 13 4 9 11 l3_13 l13_14 l3_4 l4_9 l9_11 l11_14
private lemma o1227 (g:Ctx):T g 3 4 15→F g 3 5 6→F g 5 6 9→F g 6 9 15→False:=j35 g 3 15 4 5 6 9 l3_4 l4_15 l3_5 l5_6 l6_9 l9_15
private lemma o1228 (g:Ctx):T g 3 4 15→F g 3 7 8→F g 7 8 9→F g 8 9 15→False:=j35 g 3 15 4 7 8 9 l3_4 l4_15 l3_7 l7_8 l8_9 l9_15
private lemma o1229 (g:Ctx):T g 3 4 15→F g 3 7 8→F g 7 8 11→F g 8 11 15→False:=j35 g 3 15 4 7 8 11 l3_4 l4_15 l3_7 l7_8 l8_11 l11_15
private lemma o1230 (g:Ctx):T g 3 4 15→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=j35 g 3 15 4 9 11 12 l3_4 l4_15 l3_9 l9_11 l11_12 l12_15
private lemma o1231 (g:Ctx):T g 3 4 15→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=j35 g 3 15 4 9 11 14 l3_4 l4_15 l3_9 l9_11 l11_14 l14_15
private lemma o1232 (g:Ctx):T g 3 4 15→F g 3 9 12→F g 9 12 14→F g 12 14 15→False:=j35 g 3 15 4 9 12 14 l3_4 l4_15 l3_9 l9_12 l12_14 l14_15
private lemma o1233 (g:Ctx):T g 3 4 15→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 3 15 4 12 13 14 l3_4 l4_15 l3_12 l12_13 l13_14 l14_15
private lemma o1234 (g:Ctx):T g 3 9 15→F g 3 4 6→F g 4 6 9→F g 6 9 15→False:=j35 g 3 15 9 4 6 9 l3_9 l9_15 l3_4 l4_6 l6_9 l9_15
private lemma o1235 (g:Ctx):T g 3 9 15→F g 3 5 6→F g 5 6 9→F g 6 9 15→False:=j35 g 3 15 9 5 6 9 l3_9 l9_15 l3_5 l5_6 l6_9 l9_15
private lemma o1236 (g:Ctx):T g 3 9 15→F g 3 6 11→F g 6 11 12→F g 11 12 15→False:=j35 g 3 15 9 6 11 12 l3_9 l9_15 l3_6 l6_11 l11_12 l12_15
private lemma o1237 (g:Ctx):T g 3 9 15→F g 3 6 11→F g 6 11 14→F g 11 14 15→False:=j35 g 3 15 9 6 11 14 l3_9 l9_15 l3_6 l6_11 l11_14 l14_15
private lemma o1238 (g:Ctx):T g 3 9 15→F g 3 6 12→F g 6 12 14→F g 12 14 15→False:=j35 g 3 15 9 6 12 14 l3_9 l9_15 l3_6 l6_12 l12_14 l14_15
private lemma o1239 (g:Ctx):T g 3 9 15→F g 3 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 3 15 9 11 12 14 l3_9 l9_15 l3_11 l11_12 l12_14 l14_15
private lemma o1240 (g:Ctx):T g 3 9 15→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 3 15 9 12 13 14 l3_9 l9_15 l3_12 l12_13 l13_14 l14_15
private lemma o1241 (g:Ctx):T g 3 11 15→F g 3 4 9→F g 4 9 11→F g 9 11 15→False:=j35 g 3 15 11 4 9 11 l3_11 l11_15 l3_4 l4_9 l9_11 l11_15
private lemma o1242 (g:Ctx):T g 3 11 15→F g 3 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 3 15 11 12 13 14 l3_11 l11_15 l3_12 l12_13 l13_14 l14_15
private lemma o1243 (g:Ctx):T g 3 12 15→F g 3 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 3 15 12 9 11 13 l3_12 l12_15 l3_9 l9_11 l11_13 l13_15
private lemma o1244 (g:Ctx):T g 3 12 15→F g 3 9 11→F g 9 11 14→F g 11 14 15→False:=j35 g 3 15 12 9 11 14 l3_12 l12_15 l3_9 l9_11 l11_14 l14_15
private lemma o1245 (g:Ctx):T g 3 12 15→F g 3 9 13→F g 9 13 14→F g 13 14 15→False:=j35 g 3 15 12 9 13 14 l3_12 l12_15 l3_9 l9_13 l13_14 l14_15
private lemma o1246 (g:Ctx):T g 3 12 15→F g 3 11 13→F g 11 13 14→F g 13 14 15→False:=j35 g 3 15 12 11 13 14 l3_12 l12_15 l3_11 l11_13 l13_14 l14_15
private lemma o1247 (g:Ctx):T g 3 14 15→F g 3 4 9→F g 4 9 11→F g 9 11 15→False:=j35 g 3 15 14 4 9 11 l3_14 l14_15 l3_4 l4_9 l9_11 l11_15
private lemma o1248 (g:Ctx):T g 3 14 15→F g 3 5 6→F g 5 6 9→F g 6 9 15→False:=j35 g 3 15 14 5 6 9 l3_14 l14_15 l3_5 l5_6 l6_9 l9_15
private lemma o1249 (g:Ctx):T g 3 14 15→F g 3 9 11→F g 9 11 12→F g 11 12 15→False:=j35 g 3 15 14 9 11 12 l3_14 l14_15 l3_9 l9_11 l11_12 l12_15
private lemma o1250 (g:Ctx):T g 3 14 15→F g 3 9 11→F g 9 11 13→F g 11 13 15→False:=j35 g 3 15 14 9 11 13 l3_14 l14_15 l3_9 l9_11 l11_13 l13_15
private lemma o1251 (g:Ctx):T g 3 14 15→F g 3 9 12→F g 9 12 13→F g 12 13 15→False:=j35 g 3 15 14 9 12 13 l3_14 l14_15 l3_9 l9_12 l12_13 l13_15
private lemma o1252 (g:Ctx):T g 3 14 15→F g 3 11 12→F g 11 12 13→F g 12 13 15→False:=j35 g 3 15 14 11 12 13 l3_14 l14_15 l3_11 l11_12 l12_13 l13_15
private lemma o1253 (g:Ctx):T g 4 6 9→F g 4 5 7→F g 5 7 8→F g 7 8 9→False:=j35 g 4 9 6 5 7 8 l4_6 l6_9 l4_5 l5_7 l7_8 l8_9
private lemma o1254 (g:Ctx):T g 4 6 8→T g 6 8 10→F g 4 5 7→F g 5 7 10→False:=j44 g 4 10 6 8 5 7 l4_6 l6_8 l8_10 l4_5 l5_7 l7_10
private lemma o1255 (g:Ctx):T g 4 5 6→T g 5 6 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 5 6 7 8 l4_5 l5_6 l6_11 l4_7 l7_8 l8_11
private lemma o1256 (g:Ctx):T g 4 5 6→T g 5 6 11→F g 4 8 10→F g 8 10 11→False:=j44 g 4 11 5 6 8 10 l4_5 l5_6 l6_11 l4_8 l8_10 l10_11
private lemma o1257 (g:Ctx):T g 4 5 9→T g 5 9 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 5 9 7 8 l4_5 l5_9 l9_11 l4_7 l7_8 l8_11
private lemma o1258 (g:Ctx):T g 4 5 9→T g 5 9 11→F g 4 8 10→F g 8 10 11→False:=j44 g 4 11 5 9 8 10 l4_5 l5_9 l9_11 l4_8 l8_10 l10_11
private lemma o1259 (g:Ctx):T g 4 6 9→T g 6 9 11→F g 4 7 8→F g 7 8 11→False:=j44 g 4 11 6 9 7 8 l4_6 l6_9 l9_11 l4_7 l7_8 l8_11
private lemma o1260 (g:Ctx):T g 4 9 11→F g 4 5 7→F g 5 7 8→F g 7 8 11→False:=j35 g 4 11 9 5 7 8 l4_9 l9_11 l4_5 l5_7 l7_8 l8_11
private lemma o1261 (g:Ctx):T g 4 9 11→F g 4 5 8→F g 5 8 10→F g 8 10 11→False:=j35 g 4 11 9 5 8 10 l4_9 l9_11 l4_5 l5_8 l8_10 l10_11
private lemma o1262 (g:Ctx):T g 4 9 11→F g 4 6 7→F g 6 7 8→F g 7 8 11→False:=j35 g 4 11 9 6 7 8 l4_9 l9_11 l4_6 l6_7 l7_8 l8_11
private lemma o1263 (g:Ctx):T g 4 9 11→F g 4 6 8→F g 6 8 10→F g 8 10 11→False:=j35 g 4 11 9 6 8 10 l4_9 l9_11 l4_6 l6_8 l8_10 l10_11
private lemma o1264 (g:Ctx):T g 4 5 6→T g 5 6 12→F g 4 8 10→F g 8 10 12→False:=j44 g 4 12 5 6 8 10 l4_5 l5_6 l6_12 l4_8 l8_10 l10_12
private lemma o1265 (g:Ctx):T g 4 6 10→T g 6 10 12→F g 4 5 7→F g 5 7 12→False:=j44 g 4 12 6 10 5 7 l4_6 l6_10 l10_12 l4_5 l5_7 l7_12
private lemma o1266 (g:Ctx):T g 4 9 10→T g 9 10 12→F g 4 6 7→F g 6 7 12→False:=j44 g 4 12 9 10 6 7 l4_9 l9_10 l10_12 l4_6 l6_7 l7_12
private lemma o1267 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 5 6→F g 5 6 12→False:=j44 g 4 12 9 11 5 6 l4_9 l9_11 l11_12 l4_5 l5_6 l6_12
private lemma o1268 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 5 8→F g 5 8 12→False:=j44 g 4 12 9 11 5 8 l4_9 l9_11 l11_12 l4_5 l5_8 l8_12
private lemma o1269 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 6 8→F g 6 8 12→False:=j44 g 4 12 9 11 6 8 l4_9 l9_11 l11_12 l4_6 l6_8 l8_12
private lemma o1270 (g:Ctx):T g 4 9 11→T g 9 11 12→F g 4 8 10→F g 8 10 12→False:=j44 g 4 12 9 11 8 10 l4_9 l9_11 l11_12 l4_8 l8_10 l10_12
private lemma o1271 (g:Ctx):T g 4 9 12→F g 4 5 7→F g 5 7 10→F g 7 10 12→False:=j35 g 4 12 9 5 7 10 l4_9 l9_12 l4_5 l5_7 l7_10 l10_12
private lemma o1272 (g:Ctx):T g 4 9 12→F g 4 6 8→F g 6 8 10→F g 8 10 12→False:=j35 g 4 12 9 6 8 10 l4_9 l9_12 l4_6 l6_8 l8_10 l10_12
private lemma o1273 (g:Ctx):T g 4 11 12→F g 4 6 8→F g 6 8 10→F g 8 10 12→False:=j35 g 4 12 11 6 8 10 l4_11 l11_12 l4_6 l6_8 l8_10 l10_12
private lemma o1274 (g:Ctx):T g 4 5 6→T g 5 6 13→F g 4 8 10→F g 8 10 13→False:=j44 g 4 13 5 6 8 10 l4_5 l5_6 l6_13 l4_8 l8_10 l10_13
private lemma o1275 (g:Ctx):T g 4 6 7→T g 6 7 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 7 5 10 l4_6 l6_7 l7_13 l4_5 l5_10 l10_13
private lemma o1276 (g:Ctx):T g 4 6 8→T g 6 8 13→F g 4 5 7→F g 5 7 13→False:=j44 g 4 13 6 8 5 7 l4_6 l6_8 l8_13 l4_5 l5_7 l7_13
private lemma o1277 (g:Ctx):T g 4 6 8→T g 6 8 13→F g 4 5 10→F g 5 10 13→False:=j44 g 4 13 6 8 5 10 l4_6 l6_8 l8_13 l4_5 l5_10 l10_13
private lemma o1278 (g:Ctx):T g 4 6 12→T g 6 12 13→F g 4 5 7→F g 5 7 13→False:=j44 g 4 13 6 12 5 7 l4_6 l6_12 l12_13 l4_5 l5_7 l7_13
private lemma o1279 (g:Ctx):T g 4 8 12→T g 8 12 13→F g 4 5 6→F g 5 6 13→False:=j44 g 4 13 8 12 5 6 l4_8 l8_12 l12_13 l4_5 l5_6 l6_13
private lemma o1280 (g:Ctx):T g 4 8 12→T g 8 12 13→F g 4 5 7→F g 5 7 13→False:=j44 g 4 13 8 12 5 7 l4_8 l8_12 l12_13 l4_5 l5_7 l7_13
private lemma o1281 (g:Ctx):T g 4 8 12→T g 8 12 13→F g 4 6 10→F g 6 10 13→False:=j44 g 4 13 8 12 6 10 l4_8 l8_12 l12_13 l4_6 l6_10 l10_13
private lemma o1282 (g:Ctx):T g 4 8 12→T g 8 12 13→F g 4 7 10→F g 7 10 13→False:=j44 g 4 13 8 12 7 10 l4_8 l8_12 l12_13 l4_7 l7_10 l10_13
private lemma o1283 (g:Ctx):T g 4 9 11→T g 9 11 13→F g 4 6 8→F g 6 8 13→False:=j44 g 4 13 9 11 6 8 l4_9 l9_11 l11_13 l4_6 l6_8 l8_13
private lemma o1284 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 5 7→F g 5 7 13→False:=j44 g 4 13 9 12 5 7 l4_9 l9_12 l12_13 l4_5 l5_7 l7_13
private lemma o1285 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 5 11→F g 5 11 13→False:=j44 g 4 13 9 12 5 11 l4_9 l9_12 l12_13 l4_5 l5_11 l11_13
private lemma o1286 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 6 7→F g 6 7 13→False:=j44 g 4 13 9 12 6 7 l4_9 l9_12 l12_13 l4_6 l6_7 l7_13
private lemma o1287 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 6 8→F g 6 8 13→False:=j44 g 4 13 9 12 6 8 l4_9 l9_12 l12_13 l4_6 l6_8 l8_13
private lemma o1288 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 6 11→F g 6 11 13→False:=j44 g 4 13 9 12 6 11 l4_9 l9_12 l12_13 l4_6 l6_11 l11_13
private lemma o1289 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 7 8→F g 7 8 13→False:=j44 g 4 13 9 12 7 8 l4_9 l9_12 l12_13 l4_7 l7_8 l8_13
private lemma o1290 (g:Ctx):T g 4 9 12→T g 9 12 13→F g 4 11 12→F g 11 12 13→False:=j44 g 4 13 9 12 11 12 l4_9 l9_12 l12_13 l4_11 l11_12 l12_13
private lemma o1291 (g:Ctx):T g 4 8 13→F g 4 5 7→F g 5 7 10→F g 7 10 13→False:=j35 g 4 13 8 5 7 10 l4_8 l8_13 l4_5 l5_7 l7_10 l10_13
private lemma o1292 (g:Ctx):T g 4 12 13→F g 4 5 7→F g 5 7 8→F g 7 8 13→False:=j35 g 4 13 12 5 7 8 l4_12 l12_13 l4_5 l5_7 l7_8 l8_13
private lemma o1293 (g:Ctx):T g 4 6 13→T g 6 13 14→F g 4 7 10→F g 7 10 14→False:=j44 g 4 14 6 13 7 10 l4_6 l6_13 l13_14 l4_7 l7_10 l10_14
private lemma o1294 (g:Ctx):T g 4 8 10→T g 8 10 14→F g 4 6 13→F g 6 13 14→False:=j44 g 4 14 8 10 6 13 l4_8 l8_10 l10_14 l4_6 l6_13 l13_14
private lemma o1295 (g:Ctx):T g 4 8 12→T g 8 12 14→F g 4 6 10→F g 6 10 14→False:=j44 g 4 14 8 12 6 10 l4_8 l8_12 l12_14 l4_6 l6_10 l10_14
private lemma o1296 (g:Ctx):T g 4 8 12→T g 8 12 14→F g 4 6 13→F g 6 13 14→False:=j44 g 4 14 8 12 6 13 l4_8 l8_12 l12_14 l4_6 l6_13 l13_14
private lemma o1297 (g:Ctx):T g 4 9 11→T g 9 11 14→F g 4 5 6→F g 5 6 14→False:=j44 g 4 14 9 11 5 6 l4_9 l9_11 l11_14 l4_5 l5_6 l6_14
private lemma o1298 (g:Ctx):T g 4 9 14→F g 4 5 11→F g 5 11 12→F g 11 12 14→False:=j35 g 4 14 9 5 11 12 l4_9 l9_14 l4_5 l5_11 l11_12 l12_14
private lemma o1299 (g:Ctx):T g 4 9 14→F g 4 5 11→F g 5 11 13→F g 11 13 14→False:=j35 g 4 14 9 5 11 13 l4_9 l9_14 l4_5 l5_11 l11_13 l13_14
private lemma o1300 (g:Ctx):T g 4 9 14→F g 4 6 11→F g 6 11 12→F g 11 12 14→False:=j35 g 4 14 9 6 11 12 l4_9 l9_14 l4_6 l6_11 l11_12 l12_14
private lemma o1301 (g:Ctx):T g 4 9 14→F g 4 6 11→F g 6 11 13→F g 11 13 14→False:=j35 g 4 14 9 6 11 13 l4_9 l9_14 l4_6 l6_11 l11_13 l13_14
private lemma o1302 (g:Ctx):T g 4 9 14→F g 4 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 4 14 9 8 12 13 l4_9 l9_14 l4_8 l8_12 l12_13 l13_14
private lemma o1303 (g:Ctx):T g 4 9 14→F g 4 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 4 14 9 11 12 13 l4_9 l9_14 l4_11 l11_12 l12_13 l13_14
private lemma o1304 (g:Ctx):T g 4 6 9→T g 6 9 15→F g 4 11 12→F g 11 12 15→False:=j44 g 4 15 6 9 11 12 l4_6 l6_9 l9_15 l4_11 l11_12 l12_15
private lemma o1305 (g:Ctx):T g 4 9 15→F g 4 6 11→F g 6 11 12→F g 11 12 15→False:=j35 g 4 15 9 6 11 12 l4_9 l9_15 l4_6 l6_11 l11_12 l12_15
private lemma o1306 (g:Ctx):T g 4 9 15→F g 4 6 11→F g 6 11 14→F g 11 14 15→False:=j35 g 4 15 9 6 11 14 l4_9 l9_15 l4_6 l6_11 l11_14 l14_15
private lemma o1307 (g:Ctx):T g 4 9 15→F g 4 6 12→F g 6 12 14→F g 12 14 15→False:=j35 g 4 15 9 6 12 14 l4_9 l9_15 l4_6 l6_12 l12_14 l14_15
private lemma o1308 (g:Ctx):T g 4 9 15→F g 4 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 4 15 9 12 13 14 l4_9 l9_15 l4_12 l12_13 l13_14 l14_15
private lemma o1309 (g:Ctx):T g 5 8 9→T g 8 9 11→F g 5 7 8→F g 7 8 11→False:=j44 g 5 11 8 9 7 8 l5_8 l8_9 l9_11 l5_7 l7_8 l8_11
private lemma o1310 (g:Ctx):T g 5 6 8→T g 6 8 12→F g 5 7 10→F g 7 10 12→False:=j44 g 5 12 6 8 7 10 l5_6 l6_8 l8_12 l5_7 l7_10 l10_12
private lemma o1311 (g:Ctx):T g 5 6 8→T g 6 8 12→F g 5 8 10→F g 8 10 12→False:=j44 g 5 12 6 8 8 10 l5_6 l6_8 l8_12 l5_8 l8_10 l10_12
private lemma o1312 (g:Ctx):T g 5 6 11→T g 6 11 12→F g 5 7 8→F g 7 8 12→False:=j44 g 5 12 6 11 7 8 l5_6 l6_11 l11_12 l5_7 l7_8 l8_12
private lemma o1313 (g:Ctx):T g 5 6 11→T g 6 11 12→F g 5 7 10→F g 7 10 12→False:=j44 g 5 12 6 11 7 10 l5_6 l6_11 l11_12 l5_7 l7_10 l10_12
private lemma o1314 (g:Ctx):T g 5 6 11→T g 6 11 12→F g 5 8 10→F g 8 10 12→False:=j44 g 5 12 6 11 8 10 l5_6 l6_11 l11_12 l5_8 l8_10 l10_12
private lemma o1315 (g:Ctx):T g 5 9 11→T g 9 11 12→F g 5 7 8→F g 7 8 12→False:=j44 g 5 12 9 11 7 8 l5_9 l9_11 l11_12 l5_7 l7_8 l8_12
private lemma o1316 (g:Ctx):T g 5 9 11→T g 9 11 12→F g 5 7 10→F g 7 10 12→False:=j44 g 5 12 9 11 7 10 l5_9 l9_11 l11_12 l5_7 l7_10 l10_12
private lemma o1317 (g:Ctx):T g 5 9 11→T g 9 11 12→F g 5 8 10→F g 8 10 12→False:=j44 g 5 12 9 11 8 10 l5_9 l9_11 l11_12 l5_8 l8_10 l10_12
private lemma o1318 (g:Ctx):T g 5 6 12→F g 5 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 5 12 6 7 8 11 l5_6 l6_12 l5_7 l7_8 l8_11 l11_12
private lemma o1319 (g:Ctx):T g 5 6 8→T g 6 8 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 6 8 7 10 l5_6 l6_8 l8_13 l5_7 l7_10 l10_13
private lemma o1320 (g:Ctx):T g 5 6 8→T g 6 8 13→F g 5 8 10→F g 8 10 13→False:=j44 g 5 13 6 8 8 10 l5_6 l6_8 l8_13 l5_8 l8_10 l10_13
private lemma o1321 (g:Ctx):T g 5 6 11→T g 6 11 13→F g 5 7 8→F g 7 8 13→False:=j44 g 5 13 6 11 7 8 l5_6 l6_11 l11_13 l5_7 l7_8 l8_13
private lemma o1322 (g:Ctx):T g 5 6 11→T g 6 11 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 6 11 7 10 l5_6 l6_11 l11_13 l5_7 l7_10 l10_13
private lemma o1323 (g:Ctx):T g 5 6 11→T g 6 11 13→F g 5 8 10→F g 8 10 13→False:=j44 g 5 13 6 11 8 10 l5_6 l6_11 l11_13 l5_8 l8_10 l10_13
private lemma o1324 (g:Ctx):T g 5 6 11→T g 6 11 13→F g 5 10 12→F g 10 12 13→False:=j44 g 5 13 6 11 10 12 l5_6 l6_11 l11_13 l5_10 l10_12 l12_13
private lemma o1325 (g:Ctx):T g 5 6 12→T g 6 12 13→F g 5 7 8→F g 7 8 13→False:=j44 g 5 13 6 12 7 8 l5_6 l6_12 l12_13 l5_7 l7_8 l8_13
private lemma o1326 (g:Ctx):T g 5 6 12→T g 6 12 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 6 12 7 10 l5_6 l6_12 l12_13 l5_7 l7_10 l10_13
private lemma o1327 (g:Ctx):T g 5 6 12→T g 6 12 13→F g 5 8 10→F g 8 10 13→False:=j44 g 5 13 6 12 8 10 l5_6 l6_12 l12_13 l5_8 l8_10 l10_13
private lemma o1328 (g:Ctx):T g 5 9 11→T g 9 11 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 9 11 7 10 l5_9 l9_11 l11_13 l5_7 l7_10 l10_13
private lemma o1329 (g:Ctx):T g 5 9 12→T g 9 12 13→F g 5 7 8→F g 7 8 13→False:=j44 g 5 13 9 12 7 8 l5_9 l9_12 l12_13 l5_7 l7_8 l8_13
private lemma o1330 (g:Ctx):T g 5 9 12→T g 9 12 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 9 12 7 10 l5_9 l9_12 l12_13 l5_7 l7_10 l10_13
private lemma o1331 (g:Ctx):T g 5 11 12→T g 11 12 13→F g 5 7 8→F g 7 8 13→False:=j44 g 5 13 11 12 7 8 l5_11 l11_12 l12_13 l5_7 l7_8 l8_13
private lemma o1332 (g:Ctx):T g 5 11 12→T g 11 12 13→F g 5 7 10→F g 7 10 13→False:=j44 g 5 13 11 12 7 10 l5_11 l11_12 l12_13 l5_7 l7_10 l10_13
private lemma o1333 (g:Ctx):T g 5 11 12→T g 11 12 13→F g 5 8 10→F g 8 10 13→False:=j44 g 5 13 11 12 8 10 l5_11 l11_12 l12_13 l5_8 l8_10 l10_13
private lemma o1334 (g:Ctx):T g 5 6 11→T g 6 11 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 6 11 8 13 l5_6 l6_11 l11_14 l5_8 l8_13 l13_14
private lemma o1335 (g:Ctx):T g 5 6 11→T g 6 11 14→F g 5 10 13→F g 10 13 14→False:=j44 g 5 14 6 11 10 13 l5_6 l6_11 l11_14 l5_10 l10_13 l13_14
private lemma o1336 (g:Ctx):T g 5 6 12→T g 6 12 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 6 12 8 13 l5_6 l6_12 l12_14 l5_8 l8_13 l13_14
private lemma o1337 (g:Ctx):T g 5 9 11→T g 9 11 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 9 11 8 13 l5_9 l9_11 l11_14 l5_8 l8_13 l13_14
private lemma o1338 (g:Ctx):T g 5 9 12→T g 9 12 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 9 12 8 13 l5_9 l9_12 l12_14 l5_8 l8_13 l13_14
private lemma o1339 (g:Ctx):T g 5 10 11→T g 10 11 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 10 11 8 13 l5_10 l10_11 l11_14 l5_8 l8_13 l13_14
private lemma o1340 (g:Ctx):T g 5 11 12→T g 11 12 14→F g 5 8 13→F g 8 13 14→False:=j44 g 5 14 11 12 8 13 l5_11 l11_12 l12_14 l5_8 l8_13 l13_14
private lemma o1341 (g:Ctx):T g 5 11 12→T g 11 12 14→F g 5 10 13→F g 10 13 14→False:=j44 g 5 14 11 12 10 13 l5_11 l11_12 l12_14 l5_10 l10_13 l13_14
private lemma o1342 (g:Ctx):T g 5 6 14→F g 5 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 5 14 6 8 10 13 l5_6 l6_14 l5_8 l8_10 l10_13 l13_14
private lemma o1343 (g:Ctx):T g 5 6 14→F g 5 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 5 14 6 11 12 13 l5_6 l6_14 l5_11 l11_12 l12_13 l13_14
private lemma o1344 (g:Ctx):T g 5 9 14→F g 5 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 5 14 9 8 10 13 l5_9 l9_14 l5_8 l8_10 l10_13 l13_14
private lemma o1345 (g:Ctx):T g 5 12 14→T g 12 14 15→F g 5 10 13→F g 10 13 15→False:=j44 g 5 15 12 14 10 13 l5_12 l12_14 l14_15 l5_10 l10_13 l13_15
private lemma o1346 (g:Ctx):T g 6 9 11→F g 6 7 8→F g 7 8 9→F g 8 9 11→False:=j35 g 6 11 9 7 8 9 l6_9 l9_11 l6_7 l7_8 l8_9 l9_11
private lemma o1347 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 7 8→F g 7 8 12→False:=j44 g 6 12 9 11 7 8 l6_9 l9_11 l11_12 l6_7 l7_8 l8_12
private lemma o1348 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 7 10→F g 7 10 12→False:=j44 g 6 12 9 11 7 10 l6_9 l9_11 l11_12 l6_7 l7_10 l10_12
private lemma o1349 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 8 10→F g 8 10 12→False:=j44 g 6 12 9 11 8 10 l6_9 l9_11 l11_12 l6_8 l8_10 l10_12
private lemma o1350 (g:Ctx):T g 6 9 11→T g 9 11 12→F g 6 8 11→F g 8 11 12→False:=j44 g 6 12 9 11 8 11 l6_9 l9_11 l11_12 l6_8 l8_11 l11_12
private lemma o1351 (g:Ctx):T g 6 8 12→F g 6 7 8→F g 7 8 9→F g 8 9 12→False:=j35 g 6 12 8 7 8 9 l6_8 l8_12 l6_7 l7_8 l8_9 l9_12
private lemma o1352 (g:Ctx):T g 6 8 12→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 6 12 8 7 8 11 l6_8 l8_12 l6_7 l7_8 l8_11 l11_12
private lemma o1353 (g:Ctx):T g 6 9 12→F g 6 7 8→F g 7 8 11→F g 8 11 12→False:=j35 g 6 12 9 7 8 11 l6_9 l9_12 l6_7 l7_8 l8_11 l11_12
private lemma o1354 (g:Ctx):T g 6 9 12→F g 6 7 10→F g 7 10 11→F g 10 11 12→False:=j35 g 6 12 9 7 10 11 l6_9 l9_12 l6_7 l7_10 l10_11 l11_12
private lemma o1355 (g:Ctx):T g 6 9 12→F g 6 8 10→F g 8 10 11→F g 10 11 12→False:=j35 g 6 12 9 8 10 11 l6_9 l9_12 l6_8 l8_10 l10_11 l11_12
private lemma o1356 (g:Ctx):T g 6 11 12→F g 6 7 8→F g 7 8 9→F g 8 9 12→False:=j35 g 6 12 11 7 8 9 l6_11 l11_12 l6_7 l7_8 l8_9 l9_12
private lemma o1357 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 9 11 7 8 l6_9 l9_11 l11_13 l6_7 l7_8 l8_13
private lemma o1358 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 9 11 7 10 l6_9 l9_11 l11_13 l6_7 l7_10 l10_13
private lemma o1359 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 7 12→F g 7 12 13→False:=j44 g 6 13 9 11 7 12 l6_9 l9_11 l11_13 l6_7 l7_12 l12_13
private lemma o1360 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 8 10→F g 8 10 13→False:=j44 g 6 13 9 11 8 10 l6_9 l9_11 l11_13 l6_8 l8_10 l10_13
private lemma o1361 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 8 12→F g 8 12 13→False:=j44 g 6 13 9 11 8 12 l6_9 l9_11 l11_13 l6_8 l8_12 l12_13
private lemma o1362 (g:Ctx):T g 6 9 11→T g 9 11 13→F g 6 10 12→F g 10 12 13→False:=j44 g 6 13 9 11 10 12 l6_9 l9_11 l11_13 l6_10 l10_12 l12_13
private lemma o1363 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 9 12 7 8 l6_9 l9_12 l12_13 l6_7 l7_8 l8_13
private lemma o1364 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 9 12 7 10 l6_9 l9_12 l12_13 l6_7 l7_10 l10_13
private lemma o1365 (g:Ctx):T g 6 9 12→T g 9 12 13→F g 6 8 10→F g 8 10 13→False:=j44 g 6 13 9 12 8 10 l6_9 l9_12 l12_13 l6_8 l8_10 l10_13
private lemma o1366 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 7 8→F g 7 8 13→False:=j44 g 6 13 11 12 7 8 l6_11 l11_12 l12_13 l6_7 l7_8 l8_13
private lemma o1367 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 7 10→F g 7 10 13→False:=j44 g 6 13 11 12 7 10 l6_11 l11_12 l12_13 l6_7 l7_10 l10_13
private lemma o1368 (g:Ctx):T g 6 11 12→T g 11 12 13→F g 6 8 10→F g 8 10 13→False:=j44 g 6 13 11 12 8 10 l6_11 l11_12 l12_13 l6_8 l8_10 l10_13
private lemma o1369 (g:Ctx):T g 6 8 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 8 7 8 11 l6_8 l8_13 l6_7 l7_8 l8_11 l11_13
private lemma o1370 (g:Ctx):T g 6 9 13→F g 6 7 8→F g 7 8 9→F g 8 9 13→False:=j35 g 6 13 9 7 8 9 l6_9 l9_13 l6_7 l7_8 l8_9 l9_13
private lemma o1371 (g:Ctx):T g 6 9 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 9 7 8 11 l6_9 l9_13 l6_7 l7_8 l8_11 l11_13
private lemma o1372 (g:Ctx):T g 6 9 13→F g 6 7 10→F g 7 10 11→F g 10 11 13→False:=j35 g 6 13 9 7 10 11 l6_9 l9_13 l6_7 l7_10 l10_11 l11_13
private lemma o1373 (g:Ctx):T g 6 12 13→F g 6 7 8→F g 7 8 9→F g 8 9 13→False:=j35 g 6 13 12 7 8 9 l6_12 l12_13 l6_7 l7_8 l8_9 l9_13
private lemma o1374 (g:Ctx):T g 6 12 13→F g 6 7 8→F g 7 8 11→F g 8 11 13→False:=j35 g 6 13 12 7 8 11 l6_12 l12_13 l6_7 l7_8 l8_11 l11_13
private lemma o1375 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 7 10→F g 7 10 14→False:=j44 g 6 14 9 11 7 10 l6_9 l9_11 l11_14 l6_7 l7_10 l10_14
private lemma o1376 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 7 13→F g 7 13 14→False:=j44 g 6 14 9 11 7 13 l6_9 l9_11 l11_14 l6_7 l7_13 l13_14
private lemma o1377 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 8 10→F g 8 10 14→False:=j44 g 6 14 9 11 8 10 l6_9 l9_11 l11_14 l6_8 l8_10 l10_14
private lemma o1378 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 8 11→F g 8 11 14→False:=j44 g 6 14 9 11 8 11 l6_9 l9_11 l11_14 l6_8 l8_11 l11_14
private lemma o1379 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 8 13→F g 8 13 14→False:=j44 g 6 14 9 11 8 13 l6_9 l9_11 l11_14 l6_8 l8_13 l13_14
private lemma o1380 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 10 13→F g 10 13 14→False:=j44 g 6 14 9 11 10 13 l6_9 l9_11 l11_14 l6_10 l10_13 l13_14
private lemma o1381 (g:Ctx):T g 6 9 11→T g 9 11 14→F g 6 12 13→F g 12 13 14→False:=j44 g 6 14 9 11 12 13 l6_9 l9_11 l11_14 l6_12 l12_13 l13_14
private lemma o1382 (g:Ctx):T g 6 9 12→T g 9 12 14→F g 6 8 10→F g 8 10 14→False:=j44 g 6 14 9 12 8 10 l6_9 l9_12 l12_14 l6_8 l8_10 l10_14
private lemma o1383 (g:Ctx):T g 6 9 12→T g 9 12 14→F g 6 8 13→F g 8 13 14→False:=j44 g 6 14 9 12 8 13 l6_9 l9_12 l12_14 l6_8 l8_13 l13_14
private lemma o1384 (g:Ctx):T g 6 9 12→T g 9 12 14→F g 6 10 13→F g 10 13 14→False:=j44 g 6 14 9 12 10 13 l6_9 l9_12 l12_14 l6_10 l10_13 l13_14
private lemma o1385 (g:Ctx):T g 6 9 13→T g 9 13 14→F g 6 8 10→F g 8 10 14→False:=j44 g 6 14 9 13 8 10 l6_9 l9_13 l13_14 l6_8 l8_10 l10_14
private lemma o1386 (g:Ctx):T g 6 11 12→T g 11 12 14→F g 6 8 13→F g 8 13 14→False:=j44 g 6 14 11 12 8 13 l6_11 l11_12 l12_14 l6_8 l8_13 l13_14
private lemma o1387 (g:Ctx):T g 6 11 12→T g 11 12 14→F g 6 10 13→F g 10 13 14→False:=j44 g 6 14 11 12 10 13 l6_11 l11_12 l12_14 l6_10 l10_13 l13_14
private lemma o1388 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 9→F g 8 9 14→False:=j35 g 6 14 9 7 8 9 l6_9 l9_14 l6_7 l7_8 l8_9 l9_14
private lemma o1389 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 11→F g 8 11 14→False:=j35 g 6 14 9 7 8 11 l6_9 l9_14 l6_7 l7_8 l8_11 l11_14
private lemma o1390 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 12→F g 8 12 14→False:=j35 g 6 14 9 7 8 12 l6_9 l9_14 l6_7 l7_8 l8_12 l12_14
private lemma o1391 (g:Ctx):T g 6 9 14→F g 6 7 8→F g 7 8 13→F g 8 13 14→False:=j35 g 6 14 9 7 8 13 l6_9 l9_14 l6_7 l7_8 l8_13 l13_14
private lemma o1392 (g:Ctx):T g 6 9 14→F g 6 7 10→F g 7 10 11→F g 10 11 14→False:=j35 g 6 14 9 7 10 11 l6_9 l9_14 l6_7 l7_10 l10_11 l11_14
private lemma o1393 (g:Ctx):T g 6 9 14→F g 6 7 10→F g 7 10 13→F g 10 13 14→False:=j35 g 6 14 9 7 10 13 l6_9 l9_14 l6_7 l7_10 l10_13 l13_14
private lemma o1394 (g:Ctx):T g 6 9 14→F g 6 7 11→F g 7 11 12→F g 11 12 14→False:=j35 g 6 14 9 7 11 12 l6_9 l9_14 l6_7 l7_11 l11_12 l12_14
private lemma o1395 (g:Ctx):T g 6 9 14→F g 6 7 12→F g 7 12 13→F g 12 13 14→False:=j35 g 6 14 9 7 12 13 l6_9 l9_14 l6_7 l7_12 l12_13 l13_14
private lemma o1396 (g:Ctx):T g 6 9 14→F g 6 8 10→F g 8 10 11→F g 10 11 14→False:=j35 g 6 14 9 8 10 11 l6_9 l9_14 l6_8 l8_10 l10_11 l11_14
private lemma o1397 (g:Ctx):T g 6 9 14→F g 6 8 10→F g 8 10 13→F g 10 13 14→False:=j35 g 6 14 9 8 10 13 l6_9 l9_14 l6_8 l8_10 l10_13 l13_14
private lemma o1398 (g:Ctx):T g 6 9 14→F g 6 8 12→F g 8 12 13→F g 12 13 14→False:=j35 g 6 14 9 8 12 13 l6_9 l9_14 l6_8 l8_12 l12_13 l13_14
private lemma o1399 (g:Ctx):T g 6 9 14→F g 6 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 6 14 9 10 12 13 l6_9 l9_14 l6_10 l10_12 l12_13 l13_14
private lemma o1400 (g:Ctx):T g 6 9 14→F g 6 11 12→F g 11 12 13→F g 12 13 14→False:=j35 g 6 14 9 11 12 13 l6_9 l9_14 l6_11 l11_12 l12_13 l13_14
private lemma o1401 (g:Ctx):T g 6 9 11→T g 9 11 15→F g 6 10 13→F g 10 13 15→False:=j44 g 6 15 9 11 10 13 l6_9 l9_11 l11_15 l6_10 l10_13 l13_15
private lemma o1402 (g:Ctx):T g 6 9 11→T g 9 11 15→F g 6 12 14→F g 12 14 15→False:=j44 g 6 15 9 11 12 14 l6_9 l9_11 l11_15 l6_12 l12_14 l14_15
private lemma o1403 (g:Ctx):T g 6 9 11→T g 9 11 15→F g 6 13 14→F g 13 14 15→False:=j44 g 6 15 9 11 13 14 l6_9 l9_11 l11_15 l6_13 l13_14 l14_15
private lemma o1404 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 8 10→F g 8 10 15→False:=j44 g 6 15 9 14 8 10 l6_9 l9_14 l14_15 l6_8 l8_10 l10_15
private lemma o1405 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 8 13→F g 8 13 15→False:=j44 g 6 15 9 14 8 13 l6_9 l9_14 l14_15 l6_8 l8_13 l13_15
private lemma o1406 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 10 13→F g 10 13 15→False:=j44 g 6 15 9 14 10 13 l6_9 l9_14 l14_15 l6_10 l10_13 l13_15
private lemma o1407 (g:Ctx):T g 6 9 14→T g 9 14 15→F g 6 12 13→F g 12 13 15→False:=j44 g 6 15 9 14 12 13 l6_9 l9_14 l14_15 l6_12 l12_13 l13_15
private lemma o1408 (g:Ctx):T g 6 11 12→T g 11 12 15→F g 6 10 13→F g 10 13 15→False:=j44 g 6 15 11 12 10 13 l6_11 l11_12 l12_15 l6_10 l10_13 l13_15
private lemma o1409 (g:Ctx):T g 6 11 13→T g 11 13 15→F g 6 10 12→F g 10 12 15→False:=j44 g 6 15 11 13 10 12 l6_11 l11_13 l13_15 l6_10 l10_12 l12_15
private lemma o1410 (g:Ctx):T g 6 11 13→T g 11 13 15→F g 6 10 14→F g 10 14 15→False:=j44 g 6 15 11 13 10 14 l6_11 l11_13 l13_15 l6_10 l10_14 l14_15
private lemma o1411 (g:Ctx):T g 6 11 14→T g 11 14 15→F g 6 10 13→F g 10 13 15→False:=j44 g 6 15 11 14 10 13 l6_11 l11_14 l14_15 l6_10 l10_13 l13_15
private lemma o1412 (g:Ctx):T g 6 12 14→T g 12 14 15→F g 6 10 13→F g 10 13 15→False:=j44 g 6 15 12 14 10 13 l6_12 l12_14 l14_15 l6_10 l10_13 l13_15
private lemma o1413 (g:Ctx):T g 6 9 15→F g 6 7 8→F g 7 8 9→F g 8 9 15→False:=j35 g 6 15 9 7 8 9 l6_9 l9_15 l6_7 l7_8 l8_9 l9_15
private lemma o1414 (g:Ctx):T g 6 9 15→F g 6 7 10→F g 7 10 11→F g 10 11 15→False:=j35 g 6 15 9 7 10 11 l6_9 l9_15 l6_7 l7_10 l10_11 l11_15
private lemma o1415 (g:Ctx):T g 6 9 15→F g 6 7 11→F g 7 11 12→F g 11 12 15→False:=j35 g 6 15 9 7 11 12 l6_9 l9_15 l6_7 l7_11 l11_12 l12_15
private lemma o1416 (g:Ctx):T g 6 9 15→F g 6 7 13→F g 7 13 14→F g 13 14 15→False:=j35 g 6 15 9 7 13 14 l6_9 l9_15 l6_7 l7_13 l13_14 l14_15
private lemma o1417 (g:Ctx):T g 6 9 15→F g 6 8 13→F g 8 13 14→F g 13 14 15→False:=j35 g 6 15 9 8 13 14 l6_9 l9_15 l6_8 l8_13 l13_14 l14_15
private lemma o1418 (g:Ctx):T g 6 9 15→F g 6 10 13→F g 10 13 14→F g 13 14 15→False:=j35 g 6 15 9 10 13 14 l6_9 l9_15 l6_10 l10_13 l13_14 l14_15
private lemma o1419 (g:Ctx):T g 6 9 15→F g 6 11 12→F g 11 12 14→F g 12 14 15→False:=j35 g 6 15 9 11 12 14 l6_9 l9_15 l6_11 l11_12 l12_14 l14_15
private lemma o1420 (g:Ctx):T g 6 9 15→F g 6 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 6 15 9 12 13 14 l6_9 l9_15 l6_12 l12_13 l13_14 l14_15
private lemma o1421 (g:Ctx):T g 7 8 10→T g 8 10 13→F g 7 10 11→F g 10 11 13→False:=j44 g 7 13 8 10 10 11 l7_8 l8_10 l10_13 l7_10 l10_11 l11_13
private lemma o1422 (g:Ctx):T g 7 10 12→T g 10 12 13→F g 7 8 11→F g 8 11 13→False:=j44 g 7 13 10 12 8 11 l7_10 l10_12 l12_13 l7_8 l8_11 l11_13
private lemma o1423 (g:Ctx):T g 7 8 10→T g 8 10 14→F g 7 12 13→F g 12 13 14→False:=j44 g 7 14 8 10 12 13 l7_8 l8_10 l10_14 l7_12 l12_13 l13_14
private lemma o1424 (g:Ctx):T g 7 9 11→T g 9 11 14→F g 7 10 13→F g 10 13 14→False:=j44 g 7 14 9 11 10 13 l7_9 l9_11 l11_14 l7_10 l10_13 l13_14
private lemma o1425 (g:Ctx):T g 7 9 11→T g 9 11 14→F g 7 12 13→F g 12 13 14→False:=j44 g 7 14 9 11 12 13 l7_9 l9_11 l11_14 l7_12 l12_13 l13_14
private lemma o1426 (g:Ctx):T g 7 8 10→T g 8 10 15→F g 7 10 11→F g 10 11 15→False:=j44 g 7 15 8 10 10 11 l7_8 l8_10 l10_15 l7_10 l10_11 l11_15
private lemma o1427 (g:Ctx):T g 7 9 11→T g 9 11 15→F g 7 13 14→F g 13 14 15→False:=j44 g 7 15 9 11 13 14 l7_9 l9_11 l11_15 l7_13 l13_14 l14_15
private lemma o1428 (g:Ctx):T g 8 9 11→T g 9 11 13→F g 8 10 12→F g 10 12 13→False:=j44 g 8 13 9 11 10 12 l8_9 l9_11 l11_13 l8_10 l10_12 l12_13
private lemma o1429 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 10 11→F g 10 11 14→False:=j44 g 8 14 9 11 10 11 l8_9 l9_11 l11_14 l8_10 l10_11 l11_14
private lemma o1430 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 10 12→F g 10 12 14→False:=j44 g 8 14 9 11 10 12 l8_9 l9_11 l11_14 l8_10 l10_12 l12_14
private lemma o1431 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 9 11 10 13 l8_9 l9_11 l11_14 l8_10 l10_13 l13_14
private lemma o1432 (g:Ctx):T g 8 9 11→T g 9 11 14→F g 8 12 13→F g 12 13 14→False:=j44 g 8 14 9 11 12 13 l8_9 l9_11 l11_14 l8_12 l12_13 l13_14
private lemma o1433 (g:Ctx):T g 8 9 12→T g 9 12 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 9 12 10 13 l8_9 l9_12 l12_14 l8_10 l10_13 l13_14
private lemma o1434 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 10 11→F g 10 11 14→False:=j44 g 8 14 11 12 10 11 l8_11 l11_12 l12_14 l8_10 l10_11 l11_14
private lemma o1435 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 10 13→F g 10 13 14→False:=j44 g 8 14 11 12 10 13 l8_11 l11_12 l12_14 l8_10 l10_13 l13_14
private lemma o1436 (g:Ctx):T g 8 11 12→T g 11 12 14→F g 8 12 13→F g 12 13 14→False:=j44 g 8 14 11 12 12 13 l8_11 l11_12 l12_14 l8_12 l12_13 l13_14
private lemma o1437 (g:Ctx):T g 8 9 14→F g 8 10 11→F g 10 11 13→F g 11 13 14→False:=j35 g 8 14 9 10 11 13 l8_9 l9_14 l8_10 l10_11 l11_13 l13_14
private lemma o1438 (g:Ctx):T g 8 9 14→F g 8 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 8 14 9 10 12 13 l8_9 l9_14 l8_10 l10_12 l12_13 l13_14
private lemma o1439 (g:Ctx):T g 8 9 11→T g 9 11 15→F g 8 10 14→F g 10 14 15→False:=j44 g 8 15 9 11 10 14 l8_9 l9_11 l11_15 l8_10 l10_14 l14_15
private lemma o1440 (g:Ctx):T g 8 9 11→T g 9 11 15→F g 8 12 14→F g 12 14 15→False:=j44 g 8 15 9 11 12 14 l8_9 l9_11 l11_15 l8_12 l12_14 l14_15
private lemma o1441 (g:Ctx):T g 8 9 11→T g 9 11 15→F g 8 13 14→F g 13 14 15→False:=j44 g 8 15 9 11 13 14 l8_9 l9_11 l11_15 l8_13 l13_14 l14_15
private lemma o1442 (g:Ctx):T g 8 9 14→T g 9 14 15→F g 8 12 13→F g 12 13 15→False:=j44 g 8 15 9 14 12 13 l8_9 l9_14 l14_15 l8_12 l12_13 l13_15
private lemma o1443 (g:Ctx):T g 8 11 12→T g 11 12 15→F g 8 13 14→F g 13 14 15→False:=j44 g 8 15 11 12 13 14 l8_11 l11_12 l12_15 l8_13 l13_14 l14_15
private lemma o1444 (g:Ctx):T g 8 11 14→T g 11 14 15→F g 8 10 11→F g 10 11 15→False:=j44 g 8 15 11 14 10 11 l8_11 l11_14 l14_15 l8_10 l10_11 l11_15
private lemma o1445 (g:Ctx):T g 8 11 14→T g 11 14 15→F g 8 12 13→F g 12 13 15→False:=j44 g 8 15 11 14 12 13 l8_11 l11_14 l14_15 l8_12 l12_13 l13_15
private lemma o1446 (g:Ctx):T g 8 12 14→T g 12 14 15→F g 8 10 13→F g 10 13 15→False:=j44 g 8 15 12 14 10 13 l8_12 l12_14 l14_15 l8_10 l10_13 l13_15
private lemma o1447 (g:Ctx):T g 8 9 15→F g 8 10 13→F g 10 13 14→F g 13 14 15→False:=j35 g 8 15 9 10 13 14 l8_9 l9_15 l8_10 l10_13 l13_14 l14_15
private lemma o1448 (g:Ctx):T g 8 9 15→F g 8 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 8 15 9 12 13 14 l8_9 l9_15 l8_12 l12_13 l13_14 l14_15
private lemma o1449 (g:Ctx):T g 8 13 15→F g 8 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 8 15 13 12 13 14 l8_13 l13_15 l8_12 l12_13 l13_14 l14_15
private lemma o1450 (g:Ctx):T g 9 11 12→T g 11 12 14→F g 9 12 13→F g 12 13 14→False:=j44 g 9 14 11 12 12 13 l9_11 l11_12 l12_14 l9_12 l12_13 l13_14
private lemma o1451 (g:Ctx):T g 9 11 14→F g 9 10 12→F g 10 12 13→F g 12 13 14→False:=j35 g 9 14 11 10 12 13 l9_11 l11_14 l9_10 l10_12 l12_13 l13_14
private lemma o1452 (g:Ctx):T g 9 13 14→T g 13 14 15→F g 9 12 13→F g 12 13 15→False:=j44 g 9 15 13 14 12 13 l9_13 l13_14 l14_15 l9_12 l12_13 l13_15
private lemma o1453 (g:Ctx):T g 9 11 15→F g 9 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 9 15 11 12 13 14 l9_11 l11_15 l9_12 l12_13 l13_14 l14_15
private lemma o1454 (g:Ctx):T g 10 11 12→T g 11 12 15→F g 10 13 14→F g 13 14 15→False:=j44 g 10 15 11 12 13 14 l10_11 l11_12 l12_15 l10_13 l13_14 l14_15
private lemma o1455 (g:Ctx):T g 10 11 13→T g 11 13 15→F g 10 13 14→F g 13 14 15→False:=j44 g 10 15 11 13 13 14 l10_11 l11_13 l13_15 l10_13 l13_14 l14_15
private lemma o1456 (g:Ctx):T g 10 11 14→T g 11 14 15→F g 10 12 13→F g 12 13 15→False:=j44 g 10 15 11 14 12 13 l10_11 l11_14 l14_15 l10_12 l12_13 l13_15
private lemma o1457 (g:Ctx):T g 10 11 15→F g 10 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 10 15 11 12 13 14 l10_11 l11_15 l10_12 l12_13 l13_14 l14_15
private lemma o1458 (g:Ctx):T g 11 14 15→F g 11 12 13→F g 12 13 14→F g 13 14 15→False:=j35 g 11 15 14 12 13 14 l11_14 l14_15 l11_12 l12_13 l13_14 l14_15
private lemma o1459 (g:Ctx):T g 6 7 8→False:=hu0_0 g
private lemma o1460 (g:Ctx):T g 7 8 9→False:=hu1_0 g
private lemma o1461 (g:Ctx):F g 5 6 7→False:=hu2_0 g
private lemma o1462 (g:Ctx):F g 8 9 10→False:=hu3_0 g
private lemma o1463 (g:Ctx):T g 12 13 14→False:=hn5 g
private lemma o1464 (g:Ctx):F g 6 9 11→False:=hu6_0 g
private lemma o1465 (g:Ctx):T g 1 2 3→False:=hn8 g
private lemma o1466 (g:Ctx):T g 7 8 11→False:=hn9 g
private lemma o1467 (g:Ctx):T g 5 6 9→False:=hn11 g
private lemma o1468 (g:Ctx):F g 7 8 10→False:=hu12_0 g
private lemma o1469 (g:Ctx):T g 2 5 6→False:=hn14 g
private lemma o1470 (g:Ctx):T g 5 7 8→False:=hn15 g

private lemma r0 (g:Ctx):F g 10 12 13→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>o906 g p a0 u2 a1
 have u10:=t fun p=>o907 g p a0 u2 a1
 have u11:=t fun p=>o908 g p a0 u2 a1
 have u12:=f fun p=>o1457 g p a0 u2 a1
 have u13:=f fun p=>o200 g u0 u4 p
 have u14:=f fun p=>o229 g u6 p u4
 have u15:=f fun p=>o552 g u1 p u10
 have u16:=f fun p=>o487 g p u6 u11
 have u17:=f fun p=>o203 g u13 u14 p
 have u18:=f fun p=>o1426 g u6 p u14 u12
 have u19:=f fun p=>o1414 g p u15 u14 u12
 have u20:=t fun p=>o833 g u7 p u17 u12
 have u21:=f fun p=>o253 g u18 u12 p
 have u22:=t fun p=>o766 g p u7 u5 u19
 have u23:=f fun p=>o505 g p u20 u9
 have u24:=t fun p=>o838 g p u8 u4 u21
 have u25:=t fun p=>o890 g p u8 u4 u21
 have u26:=f fun p=>o1229 g p u16 u4 u21
 have u27:=t fun p=>o847 g p u23 u5 u19
 have u28:=f fun p=>o298 g p u22 u24
 have u29:=f fun p=>o371 g p u27 u25
 o607 g u28 u3 u29 u26
private lemma r1 (g:Ctx):F g 9 12 13→T g 3 4 9→F g 6 8 12→F g 4 9 11→F g 0 1 3→F g 3 6 12→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=t fun p=>o1468 g p
 have u3:=t fun p=>r0 g p a6
 have u4:=t fun p=>o711 g p a0 u0 a6
 have u5:=t fun p=>o899 g p a0 u0 a6
 have u6:=f fun p=>o583 g u2 p u3
 have u7:=t fun p=>o947 g u4 a4 p a5
 have u8:=t fun p=>o170 g a3 p u5
 have u9:=t fun p=>o1142 g a1 u5 p a2
 have u10:=t fun p=>o1349 g u1 u8 p u6
 o360 g u7 u9 u10
private lemma r2 (g:Ctx):T g 0 9 12→F g 9 11 12→T g 8 11 12→F g 13 14 15→T g 3 4 15→T g 5 6 8→T g 6 8 10→F g 2 5 8→F g 0 1 2→F g 4 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>o948 g a0 p a9 a1
 have u7:=t fun p=>o1233 g a4 p u0 a3
 have u8:=t fun p=>o946 g a0 a8 u1 p
 have u9:=f fun p=>o86 g u4 u3 p
 have u10:=f fun p=>o87 g a7 u5 p
 have u11:=t fun p=>o933 g u6 a8 u1 p
 have u12:=f fun p=>o85 g u9 u3 p
 have u13:=f fun p=>o1043 g u11 p u10 u2
 have u14:=t fun p=>o934 g u6 a8 p u12
 have u15:=t fun p=>o1230 g a4 u13 a1 p
 have u16:=f fun p=>o345 g u14 p a6
 have u17:=t fun p=>o1443 g a2 u15 p a3
 have u18:=t fun p=>o1080 g u8 u7 u16 p
 o560 g a5 u18 u17
private lemma r3 (g:Ctx):F g 6 8 13→T g 6 8 10→T g 3 12 13→F g 0 1 2→F g 0 9 12→F g 13 14 15→T g 3 4 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>o86 g u3 u2 p
 have u5:=t fun p=>o629 g a3 p u3 u2
 have u6:=f fun p=>o85 g u4 u2 p
 have u7:=t fun p=>o23 g u1 p u5
 have u8:=f fun p=>o1021 g u7 p u3 u2
 have u9:=f fun p=>o112 g u8 u2 p
 have u10:=t fun p=>o608 g a3 u1 p u9
 have u11:=f fun p=>o395 g u10 p a1
 have u12:=f fun p=>o1171 g a6 p u11 a0
 have u13:=t fun p=>o708 g p u12 u0 a5
 have u14:=t fun p=>o17 g p a4 u13
 have u15:=t fun p=>o945 g u13 a3 u1 p
 have u16:=t fun p=>o934 g u14 a3 p u6
 have u17:=t fun p=>o1080 g u15 a2 p a0
 o345 g u16 u17 a1
private lemma r4 (g:Ctx):T g 6 8 10→F g 0 1 2→F g 4 9 11→T g 3 4 15→F g 13 14 15→T g 8 11 12→T g 8 11 14→T g 5 6 8→T g 3 4 12→T g 3 4 11→F g 6 8 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=t fun p=>o177 g a7 a0 p
 have u6:=f fun p=>o475 g p a7 a0
 have u7:=t fun p=>o1233 g a3 p u0 a4
 have u8:=t fun p=>o629 g a1 p u4 u3
 have u9:=t fun p=>o176 g u5 a0 p
 have u10:=f fun p=>o113 g u6 u3 p
 have u11:=f fun p=>o342 g u8 p u9
 have u12:=f fun p=>o112 g u10 u3 p
 have u13:=t fun p=>o608 g a1 u2 p u12
 have u14:=f fun p=>o395 g u13 p a0
 have u15:=f fun p=>o1145 g a9 p u14 a10
 have u16:=t fun p=>o900 g u15 p u0 a4
 have u17:=f fun p=>o575 g u1 p u16
 have u18:=f fun p=>r2 g p u17 a5 a4 a3 a7 a0 u11 a1 a2
 have u19:=t fun p=>r3 g p a0 u7 a1 u18 a4 a8
 have u20:=f fun p=>o560 g a7 u19 p
 have u21:=f fun p=>o260 g a6 p u20
 have u22:=f fun p=>o1443 g a5 p u20 a4
 have u23:=t fun p=>o898 g a2 p u21 a4
 have u24:=t fun p=>o703 g p a2 u17 u22
 have u25:=t fun p=>o1230 g a3 p u17 u22
 have u26:=t fun p=>o933 g u24 a1 u2 p
 o405 g u26 u25 u23
private lemma r5 (g:Ctx):F g 0 1 2→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=t fun p=>r0 g p a2
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=f fun p=>o0 g a0 u5 p
 have u14:=t fun p=>o602 g a0 u5 a1 p
 have u15:=t fun p=>o603 g a0 u5 a1 p
 have u16:=t fun p=>o604 g a0 u5 a1 p
 have u17:=t fun p=>o606 g a0 u5 a1 p
 have u18:=t fun p=>o607 g a0 u5 a1 p
 have u19:=f fun p=>o200 g u0 u6 p
 have u20:=f fun p=>o229 g u8 p u6
 have u21:=t fun p=>o629 g a0 p u9 u7
 have u22:=f fun p=>o583 g u8 p u11
 have u23:=f fun p=>o196 g u12 u1 p
 have u24:=t fun p=>o1102 g u14 p u10 u1
 have u25:=f fun p=>o203 g u19 u20 p
 have u26:=t fun p=>o21 g u5 p u21
 have u27:=t fun p=>o23 g u5 p u21
 have u28:=t fun p=>o45 g u26 u24 p
 have u29:=f fun p=>o353 g u26 p u2
 have u30:=f fun p=>o354 g u26 u24 p
 have u31:=f fun p=>o1021 g u27 p u9 u7
 have u32:=f fun p=>o363 g u28 p u8
 have u33:=t fun p=>o1101 g u14 u29 p u23
 have u34:=t fun p=>o1120 g u15 u29 p u25
 have u35:=t fun p=>o1157 g u16 u29 u7 p
 have u36:=t fun p=>o1196 g u17 u29 u7 p
 have u37:=t fun p=>o1227 g u18 u29 u7 p
 have u38:=f fun p=>o112 g u31 u7 p
 have u39:=f fun p=>o1113 g u14 p u32 u6
 have u40:=t fun p=>o1158 g u16 u32 u6 p
 have u41:=t fun p=>o1199 g u17 u32 u6 p
 have u42:=t fun p=>o1228 g u18 u32 u1 p
 have u43:=f fun p=>o173 g u34 p u30
 have u44:=t fun p=>o1420 g u37 p u3 a2
 have u45:=t fun p=>o608 g a0 u5 p u38
 have u46:=t fun p=>o252 g u22 p u40
 have u47:=t fun p=>o1448 g u42 p u3 a2
 have u48:=t fun p=>o1392 g u36 u43 u20 p
 have u49:=f fun p=>o400 g u45 p u44
 have u50:=f fun p=>o559 g u33 p u47
 have u51:=t fun p=>r1 g p u14 u50 u39 u13 u49 a2
 have u52:=f fun p=>r4 g p a0 u39 u18 a2 u40 u41 u33 u16 u15 u50
 have u53:=f fun p=>o1349 g u4 p u52 u22
 have u54:=t fun p=>o1365 g u35 u51 u52 p
 have u55:=f fun p=>o586 g u8 u54 p
 have u56:=f fun p=>o279 g u48 p u55
 have u57:=f fun p=>o1454 g u46 p u55 a2
 have u58:=t fun p=>o898 g u39 p u56 a2
 have u59:=t fun p=>o703 g p u39 u53 u57
 have u60:=t fun p=>o1230 g u18 p u53 u57
 have u61:=t fun p=>o933 g u59 a0 u5 p
 o405 g u61 u60 u58
private lemma r6 (g:Ctx):F g 4 9 11→F g 6 8 10→F g 13 14 15→T g 0 1 2→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a2
 have u10:=f fun p=>o198 g u0 a1 p
 have u11:=f fun p=>o229 g u6 p u4
 have u12:=f fun p=>o583 g u6 p u9
 have u13:=f fun p=>o1349 g u3 p a1 u12
 have u14:=f fun p=>o170 g a0 u13 p
 have u15:=t fun p=>o756 g a4 p a0 u13
 have u16:=t fun p=>o899 g u14 p u2 a2
 have u17:=t fun p=>o1028 g u15 p u8 u1
 have u18:=f fun p=>o298 g a3 p u17
 have u19:=t fun p=>o763 g u18 u7 u5 p
 have u20:=f fun p=>o967 g p u18 u7 u5
 have u21:=t fun p=>o1354 g u19 u10 u11 p
 have u22:=t fun p=>o1365 g u19 u16 a1 p
 have u23:=t fun p=>o806 g u20 a0 u13 p
 have u24:=f fun p=>o586 g u6 u22 p
 o1454 g u21 u23 u24 a2
private lemma r7 (g:Ctx):F g 1 2 5→T g 11 12 15→F g 2 3 4→F g 6 8 10→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r5 g p a2 a4
 have u10:=f fun p=>o198 g u0 a3 p
 have u11:=f fun p=>o577 g u2 p a1
 have u12:=f fun p=>o20 g u3 a2 p
 have u13:=f fun p=>o229 g u6 p u4
 have u14:=t fun p=>o763 g a0 u7 u5 p
 have u15:=t fun p=>o766 g a0 u7 u5 p
 have u16:=f fun p=>o965 g p a0 u7 u5
 have u17:=f fun p=>o191 g u8 u4 p
 have u18:=t fun p=>r6 g p a3 a4 u9 u12
 have u19:=t fun p=>o1353 g u14 u0 u4 p
 have u20:=t fun p=>o1354 g u14 u10 u13 p
 have u21:=t fun p=>o1420 g u15 p u1 a4
 have u22:=f fun p=>o190 g u17 u4 p
 have u23:=t fun p=>o1443 g u19 a1 p a4
 have u24:=t fun p=>o1454 g u20 a1 p a4
 have u25:=f fun p=>o586 g u6 p u24
 have u26:=f fun p=>o1365 g u14 p a3 u25
 have u27:=t fun p=>o796 g u16 p u26 u1
 have u28:=t fun p=>o816 g p u26 u1 a4
 have u29:=t fun p=>o134 g p u11 u27
 have u30:=t fun p=>o49 g p u11 u28
 have u31:=t fun p=>o993 g u28 u3 a2 p
 have u32:=t fun p=>o994 g u28 a0 u7 p
 have u33:=t fun p=>o1134 g u29 p u8 u4
 have u34:=t fun p=>o981 g u30 a0 p u22
 have u35:=f fun p=>o481 g p u32 u21
 have u36:=t fun p=>o1325 g u32 u21 u8 p
 have u37:=t fun p=>o1327 g u32 u21 p u25
 have u38:=f fun p=>o441 g u34 p u23
 have u39:=t fun p=>o727 g u3 p u35 u5
 have u40:=f fun p=>o490 g p u36 u23
 have u41:=f fun p=>o315 g p u39 u33
 have u42:=f fun p=>o388 g u39 p u37
 have u43:=f fun p=>o1113 g p u18 u40 u4
 have u44:=f fun p=>o1170 g u31 p u42 u38
 have u45:=t fun p=>o667 g u41 a2 u43 p
 o1308 g u45 u44 u1 a4
private lemma r8 (g:Ctx):T g 1 2 5→T g 4 5 7→F g 1 2 4→T g 0 1 2→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o32 g a2 p a0
 have u1:=f fun p=>o298 g a3 a0 p
 have u2:=t fun p=>o959 g u0 a1 a2 p
 o75 g u2 a1 u1
private lemma r9 (g:Ctx):F g 9 12 13→F g 11 12 15→F g 2 3 4→T g 4 9 11→T g 8 13 14→F g 9 11 12→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r5 g p a2 a6
 have u7:=t fun p=>o816 g p a0 u0 a6
 have u8:=t fun p=>o882 g p a0 u0 a6
 have u9:=t fun p=>o909 g a5 p u0 a6
 have u10:=f fun p=>o20 g u1 a2 p
 have u11:=t fun p=>o1260 g a3 p u5 u2
 have u12:=t fun p=>o49 g p a5 u7
 have u13:=t fun p=>o134 g p a5 u8
 have u14:=f fun p=>r8 g p u11 u10 u6
 have u15:=t fun p=>o976 g u12 u1 a2 p
 have u16:=t fun p=>o1134 g u13 p u5 u2
 have u17:=t fun p=>o766 g u14 u4 u3 p
 have u18:=t fun p=>o980 g u12 u14 u4 p
 have u19:=t fun p=>o994 g u7 u14 u4 p
 have u20:=f fun p=>o473 g u15 p u9
 have u21:=t fun p=>o1420 g u17 p u0 a6
 have u22:=f fun p=>o563 g u18 p u9
 have u23:=f fun p=>o1304 g p u17 u20 a1
 have u24:=f fun p=>o481 g p u19 u21
 have u25:=t fun p=>o1325 g u19 u21 u5 p
 have u26:=t fun p=>o715 g u1 a2 p u23
 have u27:=t fun p=>o727 g u1 p u24 u3
 have u28:=f fun p=>o490 g p u25 a4
 have u29:=f fun p=>o315 g p u27 u16
 have u30:=f fun p=>o1110 g u26 p u28 u2
 have u31:=f fun p=>o1113 g p a3 u28 u2
 have u32:=f fun p=>o1305 g p u30 u22 a1
 o667 g u29 a2 u31 u32
private lemma r10 (g:Ctx):F g 6 8 10→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a2
 have u10:=t fun p=>r5 g p a1 a2
 have u11:=f fun p=>o20 g u3 a1 p
 have u12:=f fun p=>o200 g u0 u4 p
 have u13:=f fun p=>o229 g u6 p u4
 have u14:=f fun p=>o230 g u6 p u4
 have u15:=f fun p=>o86 g u7 u5 p
 have u16:=f fun p=>o583 g u6 p u9
 have u17:=t fun p=>r6 g p a0 a2 u10 u11
 have u18:=f fun p=>o203 g u12 u13 p
 have u19:=f fun p=>o1349 g u2 p a0 u16
 have u20:=t fun p=>o1260 g u17 p u8 u4
 have u21:=t fun p=>o1263 g u17 p a0 u14
 have u22:=t fun p=>o909 g u19 p u1 a2
 have u23:=f fun p=>r8 g p u20 u11 u10
 have u24:=t fun p=>o763 g u23 u7 u5 p
 have u25:=t fun p=>o766 g u23 u7 u5 p
 have u26:=t fun p=>o767 g u23 u7 p u18
 have u27:=f fun p=>o965 g p u23 u7 u5
 have u28:=f fun p=>r7 g u23 p a1 a0 a2
 have u29:=f fun p=>o271 g u19 u28 p
 have u30:=t fun p=>o793 g u27 p u19 u28
 have u31:=t fun p=>o1415 g u25 u12 p u28
 have u32:=f fun p=>o270 g u29 u28 p
 have u33:=t fun p=>o1134 g u30 p u8 u4
 have u34:=f fun p=>o544 g p u31 u22
 have u35:=t fun p=>o777 g u23 u15 p u32
 have u36:=t fun p=>o717 g u3 a1 p u34
 have u37:=f fun p=>o466 g u36 p u6
 have u38:=f fun p=>o1259 g p u2 u37 u4
 have u39:=t fun p=>o715 g u3 a1 p u38
 have u40:=f fun p=>o461 g u39 u21 p
 have u41:=t fun p=>o1417 g u25 u40 p a2
 have u42:=t fun p=>r9 g p u28 a1 u17 u41 u19 a2
 have u43:=t fun p=>o1329 g u35 u42 u8 p
 have u44:=t fun p=>o1365 g u24 u42 a0 p
 have u45:=f fun p=>o490 g p u43 u41
 have u46:=f fun p=>o586 g u6 u44 p
 have u47:=f fun p=>o1110 g u39 p u45 u4
 have u48:=f fun p=>o1113 g p u17 u45 u4
 have u49:=t fun p=>o1418 g u25 p u46 a2
 have u50:=t fun p=>o723 g u3 a1 u48 p
 have u51:=f fun p=>o478 g p u26 u49
 have u52:=t fun p=>o1305 g u50 u47 p u28
 have u53:=t fun p=>o727 g u3 p u51 u5
 have u54:=f fun p=>o563 g p u52 u22
 have u55:=f fun p=>o315 g p u53 u33
 have u56:=f fun p=>o980 g p u23 u7 u54
 have u57:=f fun p=>o922 g p u55 a1 u48
 o658 g u57 u56 u19 u28
private lemma r11 (g:Ctx):F g 11 12 15→T g 11 12 13→F g 1 2 5→F g 9 11 12→F g 0 1 9→F g 4 6 11→T g 4 9 15→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1469 g p
 have u1:=t fun p=>o658 g a4 p a3 a0
 have u2:=t fun p=>o1305 g a6 a5 p a0
 have u3:=t fun p=>o980 g u1 a2 u0 p
 o563 g u3 u2 a1
private lemma r12 (g:Ctx):T g 4 9 11→F g 1 2 5→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r10 g p a2 a3
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=f fun p=>o200 g u0 u4 p
 have u12:=f fun p=>o229 g u6 p u4
 have u13:=t fun p=>o763 g a1 u7 u5 p
 have u14:=t fun p=>o766 g a1 u7 u5 p
 have u15:=f fun p=>o191 g u8 u4 p
 have u16:=t fun p=>o1260 g a0 p u8 u4
 have u17:=f fun p=>o196 g u10 u1 p
 have u18:=f fun p=>o203 g u11 u12 p
 have u19:=t fun p=>o1353 g u13 u0 u4 p
 have u20:=t fun p=>o1413 g u14 u0 u1 p
 have u21:=f fun p=>o190 g u15 u4 p
 have u22:=t fun p=>o760 g a1 u7 p u17
 have u23:=t fun p=>o767 g a1 u7 p u18
 have u24:=t fun p=>o1448 g u20 p u2 a3
 have u25:=f fun p=>o475 g p u22 u9
 have u26:=f fun p=>o502 g p u22 u9
 have u27:=t fun p=>o176 g u23 u9 p
 have u28:=f fun p=>o559 g u22 p u24
 have u29:=t fun p=>o727 g u3 p u25 u5
 have u30:=f fun p=>o148 g u26 u5 p
 have u31:=t fun p=>o713 g u3 a2 p u26
 have u32:=f fun p=>o388 g u29 p u27
 have u33:=f fun p=>o147 g u30 u5 p
 have u34:=t fun p=>o100 g u31 u16 p
 have u35:=f fun p=>o1111 g p a0 u32 u21
 have u36:=t fun p=>o715 g u3 a2 p u33
 have u37:=t fun p=>o99 g u34 u16 p
 have u38:=t fun p=>o721 g u3 a2 u35 p
 have u39:=t fun p=>o723 g u3 a2 u35 p
 have u40:=f fun p=>o459 g u36 p u9
 have u41:=f fun p=>o1109 g u36 p u32 u21
 have u42:=f fun p=>o315 g p u29 u37
 have u43:=t fun p=>o1308 g u39 p u2 a3
 have u44:=f fun p=>o1269 g a0 p u40 u28
 have u45:=f fun p=>o922 g p u42 a2 u35
 have u46:=t fun p=>o909 g u44 p u2 a3
 have u47:=t fun p=>r11 g p u46 a1 u44 u45 u41 u39
 have u48:=t fun p=>o1443 g u19 u47 p a3
 have u49:=f fun p=>o560 g u22 p u48
 have u50:=f fun p=>o1287 g u38 p u40 u49
 have u51:=t fun p=>o661 g u45 p u50 u2
 have u52:=t fun p=>o49 g p u44 u51
 have u53:=t fun p=>o993 g u51 u3 a2 p
 have u54:=t fun p=>o981 g u52 a1 p u21
 have u55:=t fun p=>o1170 g u53 u43 u32 p
 o441 g u54 u55 u48
private lemma r13 (g:Ctx):T g 1 12 13→T g 0 1 4→F g 0 2 3→T g 6 8 10→F g 4 6 8→F g 6 8 13→F g 1 3 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1013 g a0 p a4 a5
 have u1:=t fun p=>o1012 g a0 a6 p a5
 have u2:=t fun p=>o913 g a1 u0 a2 p
 o395 g u2 u1 a3
private lemma r14 (g:Ctx):T g 11 12 15→T g 5 6 8→F g 13 14 15→F g 2 3 4→F g 4 9 11→F g 1 4 9→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r10 g p a3 a2
 have u8:=t fun p=>o1443 g a6 a0 p a2
 have u9:=f fun p=>o164 g p u3 a4
 have u10:=f fun p=>o577 g u3 p a0
 have u11:=f fun p=>o20 g u4 a3 p
 have u12:=t fun p=>o720 g u4 a3 p a4
 have u13:=f fun p=>o475 g p a1 u7
 have u14:=f fun p=>o560 g a1 p u8
 have u15:=t fun p=>o716 g u4 a3 p u9
 have u16:=t fun p=>o653 g p a5 a4 u10
 have u17:=f fun p=>o991 g p a5 a4 u10
 have u18:=f fun p=>o999 g p a5 a4 u10
 have u19:=f fun p=>o19 g u11 a3 p
 have u20:=t fun p=>o1102 g u12 p u6 u1
 have u21:=t fun p=>o1103 g u12 p u0 u1
 have u22:=f fun p=>o113 g u13 u5 p
 have u23:=t fun p=>o727 g u4 p u13 u5
 have u24:=f fun p=>o459 g u15 p u7
 have u25:=t fun p=>o813 g u17 p u2 a2
 have u26:=t fun p=>o2 g p u19 u16
 have u27:=f fun p=>o112 g u22 u5 p
 have u28:=f fun p=>o315 g p u23 u20
 have u29:=f fun p=>o308 g u26 p u21
 have u30:=f fun p=>r13 g p u16 u28 u7 u24 u14 u29
 have u31:=t fun p=>o664 g p u30 u2 a2
 have u32:=t fun p=>o7 g p u18 u31
 have u33:=t fun p=>o942 g u31 u28 a3 p
 have u34:=t fun p=>o923 g u32 u28 p u27
 have u35:=t fun p=>o1171 g u33 u25 p u14
 o395 g u34 u35 u7
private lemma r15 (g:Ctx):F g 3 6 8→F g 1 4 9→F g 1 3 4→T g 0 11 12→T g 1 11 12→F g 6 8 12→T g 3 4 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1009 g a4 p a0 a5
 have u3:=f fun p=>o1142 g a6 p a0 a5
 have u4:=t fun p=>o1103 g a6 p u0 u1
 have u5:=t fun p=>o951 g a3 p a1 u3
 have u6:=f fun p=>o308 g p u2 u4
 o2 g u6 a2 u5
private lemma r16 (g:Ctx):F g 1 2 5→F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r10 g p a1 a2
 have u10:=f fun p=>r12 g p a0 a1 a2
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=f fun p=>o20 g u4 a1 p
 have u13:=t fun p=>o763 g a0 u7 u6 p
 have u14:=t fun p=>o766 g a0 u7 u6 p
 have u15:=f fun p=>o967 g p a0 u7 u6
 have u16:=f fun p=>o164 g p u3 u10
 have u17:=t fun p=>o720 g u4 a1 p u10
 have u18:=f fun p=>o196 g u11 u1 p
 have u19:=f fun p=>o19 g u12 a1 p
 have u20:=t fun p=>o1353 g u13 u0 u5 p
 have u21:=t fun p=>o1413 g u14 u0 u1 p
 have u22:=t fun p=>o716 g u4 a1 p u16
 have u23:=t fun p=>o1102 g u17 p u8 u1
 have u24:=t fun p=>o760 g a0 u7 p u18
 have u25:=t fun p=>o1448 g u21 p u2 a2
 have u26:=f fun p=>o459 g u22 p u9
 have u27:=f fun p=>o475 g p u24 u9
 have u28:=f fun p=>r14 g p u24 a2 a1 u10 u15 u20
 have u29:=f fun p=>o559 g u24 p u25
 have u30:=t fun p=>o727 g u4 p u27 u6
 have u31:=t fun p=>o806 g u15 u10 p u28
 have u32:=f fun p=>o315 g p u30 u23
 have u33:=f fun p=>o575 g u3 u31 p
 have u34:=t fun p=>o712 g p u33 u2 a2
 have u35:=t fun p=>o817 g p u33 u2 a2
 have u36:=t fun p=>o1010 g u35 p u26 u29
 have u37:=t fun p=>r15 g p u15 u19 u34 u35 u29 u17
 have u38:=f fun p=>o395 g p u37 u9
 have u39:=f fun p=>o913 g p u36 u32 u38
 have u40:=t fun p=>o655 g u39 u15 u10 p
 have u41:=t fun p=>o951 g u34 u39 u15 p
 have u42:=t fun p=>o1453 g u40 p u2 a2
 o472 g u17 u41 u42
private lemma r17 (g:Ctx):F g 2 3 4→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>r5 g p a0 a1
 have u5:=t fun p=>r16 g p a0 a1
 have u6:=f fun p=>o20 g u1 a0 p
 have u7:=t fun p=>o23 g u1 p u5
 have u8:=f fun p=>o298 g u4 u5 p
 have u9:=f fun p=>r8 g u5 p u6 u4
 have u10:=f fun p=>o1018 g u7 p u8 u3
 have u11:=f fun p=>o1260 g p u9 u3 u2
 have u12:=f fun p=>o116 g u10 u3 p
 have u13:=t fun p=>o720 g u1 a0 p u11
 have u14:=t fun p=>o735 g u1 p u12 u0
 have u15:=t fun p=>o1102 g u13 p u3 u0
 o65 g u14 u15 u8
private lemma r18 (g:Ctx):T g 6 8 10→T g 3 6 8→F g 13 14 15→T g 1 2 5→F g 3 9 11→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1470 g p
 have u7:=f fun p=>o360 g p a1 a0
 have u8:=f fun p=>o395 g p a1 a0
 have u9:=f fun p=>o483 g a1 a0 p
 have u10:=t fun p=>r17 g p a2
 have u11:=t fun p=>o1346 g u3 u0 u1 p
 have u12:=f fun p=>o200 g u0 u5 p
 have u13:=f fun p=>o24 g u4 u7 p
 have u14:=f fun p=>o71 g u8 a5 p
 have u15:=t fun p=>o608 g p u4 u8 a5
 have u16:=t fun p=>o731 g u4 u8 a5 p
 have u17:=f fun p=>o57 g u10 p u8
 have u18:=t fun p=>o202 g u12 p u3
 have u19:=t fun p=>o737 g u4 u14 a4 p
 have u20:=t fun p=>o739 g u4 u14 a4 p
 have u21:=t fun p=>o740 g u4 u14 a4 p
 have u22:=f fun p=>o298 g u15 a3 p
 have u23:=t fun p=>o1420 g u16 p u2 a2
 have u24:=f fun p=>o575 g u3 u19 p
 have u25:=t fun p=>o1347 g u3 u19 u0 p
 have u26:=t fun p=>o1432 g u11 u20 p u2
 have u27:=t fun p=>o1403 g u3 u21 p a2
 have u28:=t fun p=>o1427 g u18 u21 p a2
 have u29:=t fun p=>o1439 g u11 u21 u9 p
 have u30:=t fun p=>o817 g p u24 u2 a2
 have u31:=f fun p=>o484 g a1 p u26
 have u32:=f fun p=>o489 g p u25 u26
 have u33:=f fun p=>o538 g p u25 u26
 have u34:=t fun p=>o1000 g u30 u4 u8 p
 have u35:=t fun p=>o1006 g u30 u13 p u31
 have u36:=t fun p=>o735 g u4 p u32 u1
 have u37:=t fun p=>o1175 g u34 u23 u17 p
 have u38:=t fun p=>o1035 g u35 a0 u22 p
 have u39:=f fun p=>o65 g u36 p u22
 have u40:=f fun p=>o567 g u38 p u29
 have u41:=t fun p=>o1178 g u34 u23 u39 p
 have u42:=t fun p=>o1293 g u37 u27 p u40
 have u43:=f fun p=>o514 g p u41 u28
 have u44:=f fun p=>o379 g u10 p u42
 have u45:=t fun p=>o823 g p u43 u6 u1
 have u46:=t fun p=>o1176 g u34 u23 u44 p
 have u47:=f fun p=>o294 g u15 p u45
 have u48:=f fun p=>o430 g p u46 u28
 o752 g u47 u48 u33 u1
private lemma r19 (g:Ctx):F g 8 10 13→F g 6 8 10→F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=t fun p=>r0 g p a3
 have u6:=t fun p=>r10 g a1 p a3
 have u7:=f fun p=>o1360 g u1 p a1 a0
 have u8:=f fun p=>o256 g p u5 a0
 have u9:=f fun p=>o1020 g u6 p u4 u3
 have u10:=f fun p=>o1349 g u1 p a1 u8
 have u11:=f fun p=>o1191 g p u9 a2 u7
 have u12:=f fun p=>o170 g a2 u10 p
 have u13:=t fun p=>o747 g u2 p u11 u0
 have u14:=t fun p=>o866 g u9 u12 p u0
 have u15:=t fun p=>o1069 g u13 u4 u3 p
 o1365 g u15 u14 a1 a0
private lemma r20 (g:Ctx):F g 6 8 10→T g 1 2 5→F g 13 14 15→F g 4 9 11→False:=
 fun a0 _a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r0 g p a2
 have u8:=t fun p=>r10 g a0 p a2
 have u9:=t fun p=>r19 g p a0 a3 a2
 have u10:=f fun p=>o198 g u0 a0 p
 have u11:=f fun p=>o200 g u0 u2 p
 have u12:=f fun p=>o229 g u4 p u2
 have u13:=f fun p=>o583 g u4 p u7
 have u14:=f fun p=>o1020 g u8 p u5 u3
 have u15:=f fun p=>o586 g u4 u9 p
 have u16:=f fun p=>o203 g u11 u12 p
 have u17:=t fun p=>o1421 g u4 u9 u12 p
 have u18:=f fun p=>o1349 g u1 p a0 u13
 have u19:=f fun p=>o1455 g u17 p u15 a2
 have u20:=t fun p=>o690 g p u14 a3 u18
 have u21:=t fun p=>o863 g u14 a3 u18 p
 have u22:=f fun p=>o289 g u19 a2 p
 have u23:=f fun p=>o1454 g p u21 u15 a2
 have u24:=t fun p=>o865 g u14 a3 p u22
 have u25:=f fun p=>o252 g u13 u23 p
 have u26:=t fun p=>o832 g u5 p u16 u23
 have u27:=f fun p=>o1354 g p u10 u12 u23
 have u28:=t fun p=>o1380 g u1 u24 p u15
 have u29:=t fun p=>o887 g p u6 u2 u25
 have u30:=f fun p=>o506 g p u26 u28
 have u31:=f fun p=>o327 g u20 p u29
 o844 g u31 u30 u3 u27
private lemma r21 (g:Ctx):F g 9 11 12→T g 4 5 7→F g 13 14 15→T g 1 2 5→F g 4 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r17 g p a2
 have u11:=f fun p=>o170 g a4 a0 p
 have u12:=t fun p=>r20 g p a3 a2 a4
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o142 g a1 u2 p
 have u15:=f fun p=>o164 g p u4 a4
 have u16:=f fun p=>o86 g u8 u7 p
 have u17:=f fun p=>o371 g u10 p a1
 have u18:=f fun p=>o1020 g u10 p u8 u7
 have u19:=f fun p=>o196 g u13 u1 p
 have u20:=f fun p=>o374 g u10 p u14
 have u21:=f fun p=>o165 g p u4 u15
 have u22:=f fun p=>o85 g u16 u7 p
 have u23:=f fun p=>o107 g u18 a4 p
 have u24:=f fun p=>o108 g u18 u11 p
 have u25:=t fun p=>o863 g u18 a4 a0 p
 have u26:=f fun p=>o1161 g p u18 a4 a0
 have u27:=f fun p=>o106 g u23 a4 p
 have u28:=t fun p=>o868 g u24 p u3 a2
 have u29:=t fun p=>o737 g u5 p u27 a0
 have u30:=t fun p=>o1025 g u29 u8 p u19
 have u31:=t fun p=>o1026 g u29 p u9 u1
 have u32:=f fun p=>o502 g p u30 u12
 have u33:=f fun p=>o298 g p a3 u31
 have u34:=t fun p=>o844 g u17 u32 u7 p
 have u35:=t fun p=>o1022 g u29 p u32 u7
 have u36:=t fun p=>o1353 g u34 u0 u6 p
 have u37:=f fun p=>o336 g p u35 a1
 have u38:=t fun p=>o1443 g u36 u25 p a2
 have u39:=t fun p=>o626 g u33 u37 p u21
 have u40:=f fun p=>o560 g u30 p u38
 have u41:=f fun p=>o422 g u39 p u12
 have u42:=f fun p=>o1190 g p u20 u41 u40
 have u43:=t fun p=>o700 g p u42 u3 a2
 have u44:=t fun p=>o14 g p u26 u43
 have u45:=t fun p=>o944 g u43 u33 u37 p
 have u46:=t fun p=>o930 g u44 u33 p u22
 have u47:=t fun p=>o1084 g u45 u28 p u40
 o345 g u46 u47 u12
private lemma r22 (g:Ctx):F g 0 1 2→T g 4 5 7→F g 4 6 9→T g 6 8 10→F g 3 4 6→T g 3 11 12→T g 8 12 13→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o197 g u0 u1 p
 have u6:=t fun p=>o611 g a0 u2 p a7
 have u7:=f fun p=>o196 g u5 u1 p
 have u8:=t fun p=>o1025 g u6 u4 p u7
 have u9:=f fun p=>o502 g p u8 a3
 have u10:=f fun p=>o559 g u8 p a6
 have u11:=t fun p=>o1022 g u6 p u9 u3
 have u12:=t fun p=>o1165 g a5 a4 p u10
 have u13:=f fun p=>o336 g p u11 a1
 have u14:=f fun p=>o422 g p u12 a3
 o626 g a0 u13 u14 a2
private lemma r23 (g:Ctx):T g 4 5 7→T g 1 2 5→F g 13 14 15→F g 4 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r17 g p a2
 have u11:=t fun p=>r20 g p a1 a2 a3
 have u12:=t fun p=>r21 g p a0 a2 a1 a3
 have u13:=t fun p=>o142 g a0 u2 p
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=f fun p=>o200 g u0 u6 p
 have u16:=f fun p=>o1020 g u10 p u8 u7
 have u17:=f fun p=>o485 g p u4 u12
 have u18:=f fun p=>o528 g p u4 u12
 have u19:=f fun p=>o575 g u4 u12 p
 have u20:=f fun p=>o374 g u10 p u13
 have u21:=t fun p=>o202 g u15 p u4
 have u22:=f fun p=>o107 g u16 a3 p
 have u23:=t fun p=>o817 g p u19 u3 a2
 have u24:=t fun p=>o883 g p u19 u3 a2
 have u25:=f fun p=>o1458 g p u19 u3 a2
 have u26:=f fun p=>o106 g u22 a3 p
 have u27:=t fun p=>o865 g u16 a3 p u25
 have u28:=f fun p=>r18 g u11 p a2 a1 u26 u17
 have u29:=t fun p=>o1432 g u14 u27 p u3
 have u30:=f fun p=>o121 g u28 u0 p
 have u31:=t fun p=>r22 g p a0 u18 u11 u20 u24 u29 u26
 have u32:=t fun p=>o735 g u5 p u30 u1
 have u33:=f fun p=>o298 g u31 a1 p
 have u34:=f fun p=>o65 g u32 p u33
 have u35:=f fun p=>o1026 g p u33 u9 u1
 have u36:=t fun p=>o740 g u5 u35 u26 p
 have u37:=t fun p=>o1001 g u23 u5 u35 p
 have u38:=t fun p=>o1427 g u21 u36 p a2
 have u39:=t fun p=>o1453 g u36 p u3 a2
 have u40:=f fun p=>o514 g a0 p u38
 o1184 g u37 u39 u34 u40
private lemma r24 (g:Ctx):T g 0 1 2→F g 3 6 8→F g 13 14 15→F g 3 9 11→F g 0 2 3→T g 2 4 5→T g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r17 g p a2
 have u9:=f fun p=>o294 g a0 p a5
 have u10:=f fun p=>o298 g a0 a6 p
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=t fun p=>o1346 g u4 u0 u1 p
 have u13:=f fun p=>o200 g u0 u6 p
 have u14:=f fun p=>o1026 g p u10 u7 u1
 have u15:=f fun p=>o1028 g p u10 u7 u1
 have u16:=f fun p=>o196 g u11 u1 p
 have u17:=t fun p=>o202 g u13 p u4
 have u18:=t fun p=>o673 g a4 u14 a3 p
 have u19:=t fun p=>o676 g a4 u14 a3 p
 have u20:=f fun p=>o937 g p a4 u14 a3
 have u21:=f fun p=>o575 g u4 u18 p
 have u22:=t fun p=>o1403 g u4 u19 p a2
 have u23:=t fun p=>o1427 g u17 u19 p a2
 have u24:=t fun p=>o1441 g u12 u19 p a2
 have u25:=t fun p=>o1453 g u19 p u3 a2
 have u26:=t fun p=>o663 g u20 p u21 u3
 have u27:=f fun p=>o555 g u2 p u23
 have u28:=t fun p=>o1001 g u26 u5 u14 p
 have u29:=t fun p=>o1004 g u26 u9 u15 p
 have u30:=t fun p=>o1185 g u28 u25 a1 p
 have u31:=t fun p=>o1286 g u29 u25 p u27
 have u32:=f fun p=>o527 g p u30 u24
 have u33:=f fun p=>o374 g u8 p u31
 have u34:=t fun p=>o749 g u9 p u32 u16
 have u35:=t fun p=>o1182 g u28 u25 u33 p
 o427 g u34 u35 u22
private lemma r25 (g:Ctx):F g 2 6 8→T g 2 3 12→F g 13 14 15→F g 4 9 11→F g 0 1 2→T g 3 11 12→F g 6 8 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r17 g p a2
 have u8:=f fun p=>o1064 g p a5 a0 a6
 have u9:=t fun p=>o1346 g u3 u0 u1 p
 have u10:=t fun p=>o1068 g a1 u6 p a6
 have u11:=f fun p=>o1020 g u7 p u6 u5
 have u12:=t fun p=>o620 g a4 u4 u8 p
 have u13:=t fun p=>o1241 g u12 u11 a3 p
 have u14:=t fun p=>o1242 g u12 p u2 a2
 have u15:=t fun p=>o1441 g u9 u13 p a2
 have u16:=t fun p=>o1080 g a1 u14 a0 p
 o560 g u10 u16 u15
private lemma r26 (g:Ctx):F g 11 12 13→F g 4 5 7→F g 5 7 13→F g 13 14 15→F g 4 9 11→F g 0 1 2→T g 6 8 10→F g 4 6 8→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1467 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r17 g p a3
 have u8:=f fun p=>o197 g u0 u1 p
 have u9:=t fun p=>o712 g p a0 u2 a3
 have u10:=t fun p=>o817 g p a0 u2 a3
 have u11:=t fun p=>o883 g p a0 u2 a3
 have u12:=t fun p=>o900 g p a0 u2 a3
 have u13:=t fun p=>o886 g a1 u6 u1 p
 have u14:=f fun p=>o1020 g u7 p u5 u4
 have u15:=f fun p=>o196 g u8 u1 p
 have u16:=t fun p=>o949 g u9 a5 u3 p
 have u17:=f fun p=>o382 g u7 p u12
 have u18:=t fun p=>o1448 g u13 p u2 a3
 have u19:=f fun p=>o106 g u17 a4 p
 have u20:=t fun p=>o611 g a5 u3 p u19
 have u21:=t fun p=>o1025 g u20 u5 p u15
 have u22:=f fun p=>o559 g u21 p u18
 have u23:=t fun p=>o1010 g u10 p a7 u22
 have u24:=t fun p=>o1165 g u11 p a7 u22
 have u25:=t fun p=>r25 g p u16 a3 a4 a5 u11 u22
 have u26:=f fun p=>o345 g p u25 a6
 have u27:=f fun p=>o35 g p u23 u26
 have u28:=f fun p=>o915 g p u24 a5 u26
 have u29:=t fun p=>o627 g a5 u27 p a4
 have u30:=t fun p=>o692 g u28 u14 a4 p
 have u31:=t fun p=>o953 g u9 u28 u14 p
 have u32:=t fun p=>o1453 g u30 p u2 a3
 o434 g u29 u31 u32
private lemma r27 (g:Ctx):T g 2 3 12→F g 2 6 8→F g 13 14 15→F g 1 7 8→F g 6 8 13→F g 0 1 2→F g 4 9 11→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=t fun p=>r17 g p a2
 have u5:=f fun p=>o1080 g a0 p a1 a4
 have u6:=f fun p=>o170 g a6 a7 p
 have u7:=t fun p=>o1067 g a0 p a6 a7
 have u8:=f fun p=>o1020 g u4 p u3 u2
 have u9:=t fun p=>o700 g p u5 u1 a2
 have u10:=f fun p=>o962 g p u7 a3 u0
 have u11:=f fun p=>o108 g u8 u6 p
 have u12:=t fun p=>o944 g u9 a5 u10 p
 have u13:=t fun p=>o868 g u11 p u1 a2
 o1084 g u12 u13 a1 a4
private lemma r28 (g:Ctx):F g 2 6 8→F g 0 1 2→F g 4 9 11→F g 13 14 15→F g 0 2 3→F g 1 7 8→F g 6 8 13→F g 9 11 12→False:=
 fun a0 a1 a2 a3 _a4 a5 a6 a7=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=t fun p=>r5 g a1 p a3
 have u5:=f fun p=>r27 g p a0 a3 a5 a6 a1 a2 a7
 have u6:=f fun p=>o1020 g u4 p u3 u2
 have u7:=t fun p=>o621 g a1 u1 u5 p
 have u8:=t fun p=>o623 g a1 u1 u5 p
 have u9:=f fun p=>o1168 g p u6 a2 a7
 have u10:=t fun p=>o1191 g u7 u6 a2 p
 have u11:=t fun p=>o617 g a1 u1 p u9
 have u12:=f fun p=>o578 g u0 u10 p
 have u13:=f fun p=>o1078 g u11 p a0 a6
 o1246 g u8 u13 u12 a3
private lemma r29 (g:Ctx):T g 1 2 5→F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r17 g p a2
 have u10:=t fun p=>r20 g p a0 a2 a1
 have u11:=f fun p=>r23 g p a0 a2 a1
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=f fun p=>o86 g u7 u6 p
 have u14:=f fun p=>o1020 g u9 p u7 u6
 have u15:=t fun p=>o823 g p u11 u8 u1
 have u16:=t fun p=>o849 g p u11 u8 u1
 have u17:=t fun p=>o887 g u11 u8 u5 p
 have u18:=f fun p=>o196 g u12 u1 p
 have u19:=f fun p=>o85 g u13 u6 p
 have u20:=f fun p=>o107 g u14 a1 p
 have u21:=f fun p=>o1118 g p u3 u14 a1
 have u22:=f fun p=>o313 g p u9 u16
 have u23:=f fun p=>o106 g u20 a1 p
 have u24:=f fun p=>r18 g u10 p a2 a0 u23 u21
 have u25:=f fun p=>r24 g p u24 a2 u23 u22 u15 a0
 have u26:=t fun p=>o611 g u25 u4 p u23
 have u27:=t fun p=>o1025 g u26 u7 p u18
 have u28:=t fun p=>o1026 g u26 p u8 u1
 have u29:=f fun p=>o339 g a0 u28 p
 have u30:=f fun p=>o341 g a0 u28 p
 have u31:=f fun p=>o1254 g p u10 u11 u29
 have u32:=t fun p=>r26 g p u11 u30 a2 a1 u25 u10 u31
 have u33:=f fun p=>o575 g u3 p u32
 have u34:=f fun p=>o134 g u23 u33 p
 have u35:=t fun p=>o690 g p u14 a1 u33
 have u36:=t fun p=>o863 g u14 a1 u33 p
 have u37:=f fun p=>o1156 g p u14 a1 u33
 have u38:=t fun p=>o1443 g u17 u36 p a2
 have u39:=t fun p=>o868 g u37 p u2 a2
 have u40:=f fun p=>o560 g u27 p u38
 have u41:=t fun p=>o1292 g u39 u11 u8 p
 have u42:=f fun p=>o370 g p u41 u38
 have u43:=t fun p=>r28 g p u25 a1 a2 u22 u42 u40 u33
 have u44:=f fun p=>o345 g p u43 u10
 have u45:=f fun p=>o915 g u35 p u25 u44
 have u46:=f fun p=>o930 g p u25 u44 u19
 have u47:=f fun p=>o1190 g p u45 u31 u40
 have u48:=f fun p=>o14 g u46 u34 p
 o700 g u48 u47 u2 a2
private lemma r30 (g:Ctx):F g 9 11 12→F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o170 g a1 a0 p
 have u10:=t fun p=>r0 g p a2
 have u11:=t fun p=>r17 g p a2
 have u12:=f fun p=>r29 g p a1 a2
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=f fun p=>o86 g u8 u6 p
 have u15:=t fun p=>o899 g u9 p u2 a2
 have u16:=f fun p=>o583 g u7 p u10
 have u17:=f fun p=>o1020 g u11 p u8 u6
 have u18:=t fun p=>o629 g p u12 u8 u6
 have u19:=t fun p=>o763 g u12 u8 u6 p
 have u20:=f fun p=>o967 g p u12 u8 u6
 have u21:=f fun p=>o196 g u13 u1 p
 have u22:=f fun p=>o85 g u14 u6 p
 have u23:=f fun p=>o107 g u17 a1 p
 have u24:=t fun p=>o785 g p u17 a1 a0
 have u25:=t fun p=>o863 g u17 a1 a0 p
 have u26:=t fun p=>o1353 g u19 u0 u5 p
 have u27:=t fun p=>o1363 g u19 u15 u0 p
 have u28:=f fun p=>o990 g p u20 a1 a0
 have u29:=t fun p=>o760 g u12 u8 p u21
 have u30:=f fun p=>o106 g u23 a1 p
 have u31:=f fun p=>o954 g u24 p u12 u8
 have u32:=t fun p=>o252 g u16 p u26
 have u33:=t fun p=>o1443 g u26 u25 p a2
 have u34:=t fun p=>o798 g u28 p u2 a2
 have u35:=t fun p=>o737 g u4 p u30 a0
 have u36:=t fun p=>o1454 g u32 u25 p a2
 have u37:=f fun p=>o539 g p u27 u33
 have u38:=f fun p=>o560 g u29 p u33
 have u39:=t fun p=>o1191 g u34 u17 a1 p
 have u40:=f fun p=>o586 g u7 p u36
 have u41:=t fun p=>o1024 g u35 p u37 u1
 have u42:=t fun p=>o1190 g u34 u31 p u38
 have u43:=t fun p=>o1360 g u3 u39 p u40
 have u44:=f fun p=>o295 g u18 p u41
 have u45:=f fun p=>o422 g p u42 u43
 have u46:=t fun p=>o756 g u44 p a1 a0
 o79 g u45 u22 u46
private lemma r31 (g:Ctx):T g 2 3 9→F g 2 4 6→F g 13 14 15→F g 5 7 13→F g 4 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r0 g p a2
 have u8:=f fun p=>r29 g p a4 a2
 have u9:=t fun p=>r30 g p a4 a2
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=f fun p=>o583 g u5 p u7
 have u12:=t fun p=>o766 g u8 u6 u4 p
 have u13:=f fun p=>o965 g p u8 u6 u4
 have u14:=f fun p=>o445 g p u3 u9
 have u15:=f fun p=>o575 g u3 u9 p
 have u16:=f fun p=>o196 g u10 u1 p
 have u17:=t fun p=>o1349 g u3 u9 p u11
 have u18:=t fun p=>o1413 g u12 u0 u1 p
 have u19:=t fun p=>o1420 g u12 p u2 a2
 have u20:=t fun p=>o70 g p u14 a0
 have u21:=f fun p=>o79 g a1 u14 p
 have u22:=t fun p=>o712 g p u15 u2 a2
 have u23:=t fun p=>o817 g p u15 u2 a2
 have u24:=t fun p=>o760 g u8 u6 p u16
 have u25:=t fun p=>o1023 g a0 a1 p u16
 have u26:=t fun p=>o1448 g u18 p u2 a2
 have u27:=f fun p=>o395 g u20 p u17
 have u28:=f fun p=>o502 g p u24 u17
 have u29:=f fun p=>o526 g u25 p u26
 have u30:=t fun p=>o1022 g a0 p u28 u4
 have u31:=t fun p=>o1009 g u23 p u27 u29
 have u32:=f fun p=>o34 g p u30 u8
 have u33:=t fun p=>o759 g u32 u21 a4 p
 have u34:=t fun p=>o1002 g u23 u32 a1 p
 have u35:=t fun p=>o1453 g u33 p u2 a2
 have u36:=t fun p=>o1278 g u34 u19 p a3
 have u37:=f fun p=>o406 g a0 p u35
 have u38:=f fun p=>o320 g p u30 u36
 have u39:=t fun p=>o950 g u22 p u13 u37
 o911 g u39 u31 u38 a1
private lemma r32 (g:Ctx):T g 4 6 8→F g 6 8 13→F g 13 14 15→F g 4 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a2
 have u10:=t fun p=>r17 g p a2
 have u11:=f fun p=>r29 g p a3 a2
 have u12:=t fun p=>r30 g p a3 a2
 have u13:=f fun p=>o201 g u0 a1 p
 have u14:=f fun p=>o293 g u2 a2 p
 have u15:=f fun p=>o164 g p u3 a3
 have u16:=f fun p=>o583 g u6 p u9
 have u17:=f fun p=>o375 g u10 p a0
 have u18:=f fun p=>o38 g u11 u7 p
 have u19:=t fun p=>o629 g p u11 u7 u5
 have u20:=t fun p=>o762 g u11 u7 p a1
 have u21:=t fun p=>o766 g u11 u7 u5 p
 have u22:=t fun p=>o772 g u11 p u8 u1
 have u23:=f fun p=>o575 g u3 u12 p
 have u24:=f fun p=>o292 g u14 a2 p
 have u25:=t fun p=>o1349 g u3 u12 p u16
 have u26:=f fun p=>o105 g u17 u15 p
 have u27:=t fun p=>o1416 g u21 u13 p a2
 have u28:=t fun p=>o1420 g u21 p u2 a2
 have u29:=t fun p=>o712 g p u23 u2 a2
 have u30:=t fun p=>o817 g p u23 u2 a2
 have u31:=f fun p=>o206 g u25 p a1
 have u32:=f fun p=>o422 g p a0 u25
 have u33:=f fun p=>o475 g p u20 u25
 have u34:=f fun p=>o502 g p u20 u25
 have u35:=f fun p=>o106 g u26 a3 p
 have u36:=f fun p=>o437 g u22 p u27
 have u37:=f fun p=>o211 g p u28 a1
 have u38:=t fun p=>o1005 g u30 u11 u7 p
 have u39:=t fun p=>o1418 g u21 u31 p a2
 have u40:=t fun p=>o727 g u4 p u33 u5
 have u41:=f fun p=>r31 g p u32 a2 u36 a3
 have u42:=t fun p=>o1006 g u30 u18 p u37
 have u43:=t fun p=>o740 g u4 u41 u35 p
 have u44:=t fun p=>o1001 g u30 u4 u41 p
 have u45:=t fun p=>o1402 g u3 u43 p u24
 have u46:=t fun p=>o1403 g u3 u43 p a2
 have u47:=t fun p=>o1453 g u43 p u2 a2
 have u48:=t fun p=>o188 g u38 u45 p
 have u49:=t fun p=>o1184 g u44 u47 p u36
 have u50:=t fun p=>o1185 g u44 u47 p a1
 have u51:=t fun p=>o189 g u48 u46 p
 have u52:=f fun p=>o315 g p u40 u49
 have u53:=f fun p=>o384 g u40 u49 p
 have u54:=f fun p=>o395 g p u50 u25
 have u55:=t fun p=>o1254 g a0 u25 p u53
 have u56:=t fun p=>o1326 g u38 u28 u53 p
 have u57:=t fun p=>o952 g u29 u52 u54 p
 have u58:=f fun p=>o371 g u10 p u55
 have u59:=f fun p=>o542 g p u56 u39
 have u60:=t fun p=>o1174 g u57 u28 u58 p
 have u61:=t fun p=>o1034 g u42 u25 p u59
 have u62:=f fun p=>o419 g p u60 u51
 have u63:=f fun p=>o295 g u19 p u61
 o748 g u63 u62 u34 u5
private lemma r33 (g:Ctx):F g 6 8 13→F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r0 g p a2
 have u9:=t fun p=>r17 g p a2
 have u10:=f fun p=>r29 g p a1 a2
 have u11:=t fun p=>r30 g p a1 a2
 have u12:=f fun p=>r32 g p a0 a2 a1
 have u13:=f fun p=>o201 g u0 a0 p
 have u14:=f fun p=>o583 g u5 p u8
 have u15:=f fun p=>o1020 g u9 p u6 u4
 have u16:=t fun p=>o762 g u10 u6 p a0
 have u17:=t fun p=>o766 g u10 u6 u4 p
 have u18:=t fun p=>o772 g u10 p u7 u1
 have u19:=f fun p=>o575 g u3 u11 p
 have u20:=t fun p=>o1349 g u3 u11 p u14
 have u21:=t fun p=>o1416 g u17 u13 p a2
 have u22:=t fun p=>o1420 g u17 p u2 a2
 have u23:=t fun p=>o817 g p u19 u2 a2
 have u24:=t fun p=>o883 g p u19 u2 a2
 have u25:=f fun p=>o475 g p u16 u20
 have u26:=f fun p=>o437 g u18 p u21
 have u27:=f fun p=>o211 g p u22 a0
 have u28:=t fun p=>o1165 g u24 p u12 u27
 have u29:=t fun p=>o94 g p u25 u28
 have u30:=f fun p=>o954 g p u28 u10 u6
 have u31:=f fun p=>o371 g u9 u29 p
 have u32:=t fun p=>o787 g u30 u15 a1 p
 have u33:=t fun p=>o1008 g u23 u30 u15 p
 have u34:=t fun p=>o1453 g u32 p u2 a2
 o1284 g u33 u34 u31 u26
private lemma r34 (g:Ctx):F g 4 9 11→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r0 g p a1
 have u9:=t fun p=>r17 g p a1
 have u10:=f fun p=>r29 g p a0 a1
 have u11:=t fun p=>r30 g p a0 a1
 have u12:=t fun p=>r33 g p a0 a1
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o1346 g u3 u0 u1 p
 have u15:=f fun p=>o583 g u6 p u8
 have u16:=f fun p=>o1020 g u9 p u7 u5
 have u17:=t fun p=>o766 g u10 u7 u5 p
 have u18:=f fun p=>o965 g p u10 u7 u5
 have u19:=f fun p=>o445 g p u3 u11
 have u20:=f fun p=>o575 g u3 u11 p
 have u21:=f fun p=>o196 g u13 u1 p
 have u22:=t fun p=>o1349 g u3 u11 p u15
 have u23:=f fun p=>o107 g u16 a0 p
 have u24:=t fun p=>o1413 g u17 u0 u1 p
 have u25:=t fun p=>o883 g p u20 u2 a1
 have u26:=t fun p=>o760 g u10 u7 p u21
 have u27:=f fun p=>o106 g u23 a0 p
 have u28:=t fun p=>o1448 g u24 p u2 a1
 have u29:=f fun p=>o502 g p u26 u22
 have u30:=f fun p=>o560 g u26 u12 p
 have u31:=f fun p=>o559 g u26 p u28
 have u32:=f fun p=>o1441 g u14 p u30 a1
 have u33:=t fun p=>o646 g p u18 u27 u32
 have u34:=t fun p=>o740 g u4 p u27 u32
 have u35:=t fun p=>o787 g p u16 a0 u32
 have u36:=t fun p=>o1022 g u34 p u29 u5
 have u37:=f fun p=>o305 g u33 u35 p
 have u38:=f fun p=>o34 g p u36 u10
 have u39:=t fun p=>o1165 g u25 u37 p u31
 have u40:=t fun p=>o759 g u38 p a0 u32
 have u41:=f fun p=>o422 g p u39 u22
 o79 g u41 u19 u40
private lemma r35 (g:Ctx):T g 2 3 9→F g 8 10 13→F g 2 4 6→F g 8 13 14→T g 6 8 13→F g 13 14 15→T g 6 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r17 g p a5
 have u9:=t fun p=>r34 g p a5
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=t fun p=>o1346 g u3 u0 u1 p
 have u12:=f fun p=>o86 g u6 u5 p
 have u13:=f fun p=>o191 g u7 u4 p
 have u14:=t fun p=>o1260 g u9 p u7 u4
 have u15:=f fun p=>o196 g u10 u1 p
 have u16:=f fun p=>o1441 g u11 p a3 a5
 have u17:=f fun p=>o85 g u12 u5 p
 have u18:=f fun p=>o190 g u13 u4 p
 have u19:=f fun p=>o371 g u8 p u14
 have u20:=t fun p=>o1023 g a0 a2 p u15
 have u21:=t fun p=>o1025 g a0 u6 p u15
 have u22:=t fun p=>o70 g p u17 a0
 have u23:=f fun p=>o502 g p u21 a6
 have u24:=t fun p=>o1320 g u21 a4 p a1
 have u25:=f fun p=>o395 g u22 p a6
 have u26:=f fun p=>o148 g u23 u5 p
 have u27:=t fun p=>o844 g u19 u23 u5 p
 have u28:=t fun p=>o847 g u19 u23 u5 p
 have u29:=t fun p=>o1022 g a0 p u23 u5
 have u30:=f fun p=>o147 g u26 u5 p
 have u31:=t fun p=>o1353 g u27 u0 u4 p
 have u32:=t fun p=>o1413 g u28 u0 u1 p
 have u33:=f fun p=>o320 g p u29 u14
 have u34:=f fun p=>o336 g p u29 u14
 have u35:=f fun p=>o412 g u29 p u24
 have u36:=f fun p=>o1443 g u31 p a3 a5
 have u37:=t fun p=>o1448 g u32 p u2 a5
 have u38:=f fun p=>o931 g p u33 a2 u30
 have u39:=f fun p=>o964 g p u34 a2 u30
 have u40:=f fun p=>o1126 g p u19 u35 u18
 have u41:=f fun p=>o526 g u20 p u37
 have u42:=t fun p=>o646 g p u39 u40 u16
 have u43:=t fun p=>o696 g u38 u40 p u36
 have u44:=f fun p=>o911 g u42 p u33 a2
 have u45:=f fun p=>o550 g u9 u43 p
 have u46:=f fun p=>o1009 g p u44 u25 u41
 o817 g u46 u45 u2 a5
private lemma r36 (g:Ctx):T g 2 4 5→T g 6 8 10→T g 4 5 10→T g 4 5 8→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1469 g p
 have u1:=f fun p=>o412 g a0 a3 p
 have u2:=t fun p=>o1031 g a0 a2 u0 p
 o176 g u2 a1 u1
private lemma r37 (g:Ctx):F g 4 5 6→T g 9 11 12→T g 3 9 11→T g 5 8 10→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r17 g p a4
 have u8:=t fun p=>r34 g p a4
 have u9:=f fun p=>o191 g u6 u4 p
 have u10:=t fun p=>o1260 g u8 p u6 u4
 have u11:=t fun p=>o1262 g u8 p u0 u4
 have u12:=f fun p=>o190 g u9 u4 p
 have u13:=f fun p=>o371 g u7 p u10
 have u14:=f fun p=>o374 g u7 p u11
 have u15:=t fun p=>o847 g u13 a0 u5 p
 have u16:=t fun p=>o1126 g a2 u13 p u12
 have u17:=f fun p=>o95 g u14 a0 p
 have u18:=t fun p=>o1413 g u15 u0 u1 p
 have u19:=t fun p=>o727 g u3 p u17 u5
 have u20:=t fun p=>o1448 g u18 p u2 a4
 have u21:=f fun p=>o388 g u19 p a3
 have u22:=f fun p=>o518 g u16 p u20
 o1152 g a2 a1 u21 u22
private lemma r38 (g:Ctx):T g 9 11 12→T g 6 8 10→F g 13 14 15→T g 4 6 8→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=t fun p=>o1462 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1469 g p
 have u3:=t fun p=>r0 g p a2
 have u4:=t fun p=>o161 g a3 a1 p
 have u5:=f fun p=>o495 g a4 a0 p
 have u6:=f fun p=>o523 g a3 p u0
 have u7:=f fun p=>o533 g u4 p u3
 have u8:=t fun p=>o841 g p u5 u1 a2
 have u9:=t fun p=>o1075 g u8 u2 p u7
 have u10:=t fun p=>o176 g u9 a1 p
 have u11:=t fun p=>r37 g p a0 a4 u10 a2
 have u12:=f fun p=>o502 g u11 p a1
 have u13:=t fun p=>o826 g u2 u12 u6 p
 have u14:=t fun p=>o1074 g u8 u2 u12 p
 have u15:=t fun p=>o1448 g u13 p u1 a2
 o526 g a3 u14 u15
private lemma r39 (g:Ctx):F g 5 6 8→F g 9 11 12→F g 1 2 9→F g 8 13 14→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1469 g p
 have u3:=f fun p=>o200 g u0 u1 p
 have u4:=f fun p=>o199 g u3 u1 p
 have u5:=t fun p=>o828 g u2 a0 u4 p
 have u6:=f fun p=>o1057 g p u2 a0 u4
 have u7:=f fun p=>o1443 g u5 p a3 a4
 o779 g a2 u6 a1 u7
private lemma r40 (g:Ctx):T g 6 8 10→T g 4 6 8→T g 6 8 13→F g 13 14 15→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1470 g p
 have u9:=f fun p=>o422 g p a1 a0
 have u10:=f fun p=>o525 g a1 a0 p
 have u11:=f fun p=>o527 g a1 a2 p
 have u12:=t fun p=>r17 g p a3
 have u13:=t fun p=>r34 g p a3
 have u14:=t fun p=>o1346 g u3 u0 u1 p
 have u15:=t fun p=>o1369 g a2 u0 u5 p
 have u16:=f fun p=>o229 g u7 p u5
 have u17:=f fun p=>o191 g u8 u5 p
 have u18:=f fun p=>r35 g p u10 u9 u11 a2 a3 a0
 have u19:=t fun p=>o1260 g u13 p u8 u5
 have u20:=f fun p=>o1441 g u14 p u11 a3
 have u21:=t fun p=>o210 g a2 u15 p
 have u22:=f fun p=>o190 g u17 u5 p
 have u23:=f fun p=>o192 g u17 u16 p
 have u24:=f fun p=>o29 g u4 u18 p
 have u25:=f fun p=>o371 g u12 p u19
 have u26:=t fun p=>o740 g u4 u18 p u20
 have u27:=t fun p=>o1126 g u26 u25 p u22
 have u28:=t fun p=>o1127 g u26 u25 p u23
 have u29:=t fun p=>o1134 g u26 p u8 u5
 have u30:=f fun p=>r38 g p a0 a3 a1 u26
 have u31:=f fun p=>r36 g p a0 u28 u27
 have u32:=t fun p=>o909 g u30 p u2 a3
 have u33:=t fun p=>r39 g p u30 u24 u11 a3
 have u34:=f fun p=>o475 g p u33 a0
 have u35:=f fun p=>o502 g p u33 a0
 have u36:=t fun p=>o1320 g u33 a2 p u10
 have u37:=t fun p=>o727 g u4 p u34 u6
 have u38:=t fun p=>o748 g p u31 u35 u6
 have u39:=t fun p=>o819 g u31 u35 u6 p
 have u40:=t fun p=>o822 g u31 u35 u6 p
 have u41:=f fun p=>o1104 g p u25 u35 u6
 have u42:=t fun p=>o1125 g u26 u25 u35 p
 have u43:=f fun p=>o332 g p u27 u36
 have u44:=f fun p=>o384 g u37 u29 p
 have u45:=t fun p=>o1353 g u39 u0 u5 p
 have u46:=t fun p=>o1413 g u40 u0 u1 p
 have u47:=f fun p=>o563 g u42 p u32
 have u48:=f fun p=>o928 g p u43 u35 u6
 have u49:=t fun p=>o1319 g u33 a2 u44 p
 have u50:=f fun p=>o1443 g u45 p u11 a3
 have u51:=t fun p=>o1447 g u46 u10 p a3
 have u52:=t fun p=>o687 g u48 p u30 u50
 have u53:=f fun p=>o542 g p u49 u51
 have u54:=t fun p=>o1056 g u52 p u53 u16
 have u55:=f fun p=>o295 g p u38 u54
 have u56:=t fun p=>o608 g u55 u4 p u41
 have u57:=t fun p=>o615 g u55 u4 u18 p
 have u58:=f fun p=>o399 g u56 p u21
 o1236 g u57 u58 u47 u50
private lemma r41 (g:Ctx):T g 3 9 11→T g 8 10 13→F g 3 5 8→F g 3 4 5→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1466 g p
 have u1:=t fun p=>o1468 g p
 have u2:=f fun p=>o1470 g p
 have u3:=f fun p=>o230 g u1 p u0
 have u4:=f fun p=>o191 g u2 u0 p
 have u5:=t fun p=>o1135 g a0 a2 p u3
 have u6:=f fun p=>o190 g u4 u0 p
 have u7:=f fun p=>o517 g p u5 a1
 o1126 g a0 a3 u7 u6
private lemma r42 (g:Ctx):T g 4 6 8→T g 6 8 13→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=f fun p=>o424 g p a0 a1
 have u9:=f fun p=>o527 g a0 a1 p
 have u10:=t fun p=>r0 g p a2
 have u11:=t fun p=>r17 g p a2
 have u12:=t fun p=>r34 g p a2
 have u13:=f fun p=>r40 g p a0 a1 a2
 have u14:=f fun p=>o230 g u5 p u3
 have u15:=f fun p=>o583 g u5 p u10
 have u16:=t fun p=>o1260 g u12 p u7 u3
 have u17:=t fun p=>o208 g u13 p a1
 have u18:=t fun p=>o827 g u6 p u13 u14
 have u19:=f fun p=>o1349 g u1 p u13 u15
 have u20:=f fun p=>o371 g u11 p u16
 have u21:=f fun p=>o535 g p u5 u17
 have u22:=t fun p=>o180 g u18 a1 p
 have u23:=f fun p=>o476 g p u18 a1
 have u24:=f fun p=>o504 g p u18 a1
 have u25:=f fun p=>o1259 g p u1 u21 u3
 have u26:=t fun p=>o179 g u22 a1 p
 have u27:=t fun p=>o727 g u2 p u23 u4
 have u28:=t fun p=>o844 g u20 u24 u4 p
 have u29:=f fun p=>o390 g u27 p u26
 have u30:=t fun p=>o1353 g u28 u0 u3 p
 have u31:=f fun p=>r41 g p u17 u29 u20
 have u32:=f fun p=>o1443 g u30 p u9 a2
 have u33:=t fun p=>o737 g u2 p u31 u19
 have u34:=t fun p=>o696 g p u31 u19 u32
 have u35:=t fun p=>o1022 g u33 p u24 u4
 have u36:=t fun p=>o931 g u34 p u8 u25
 o320 g u36 u35 u16
private lemma r43 (g:Ctx):F g 9 11 12→T g 6 8 13→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r17 g p a2
 have u8:=t fun p=>r30 g a0 p a2
 have u9:=f fun p=>r42 g p a1 a2
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=f fun p=>o200 g u0 u3 p
 have u12:=t fun p=>o1262 g u8 p u0 u3
 have u13:=f fun p=>o196 g u10 u1 p
 have u14:=f fun p=>o199 g u11 u3 p
 have u15:=f fun p=>o374 g u7 p u12
 have u16:=t fun p=>o859 g u15 u9 u14 p
 have u17:=t fun p=>o860 g u15 u9 u14 p
 have u18:=f fun p=>o1128 g p u15 u9 u14
 have u19:=t fun p=>o737 g u2 p u18 a0
 have u20:=t fun p=>o1023 g u19 p u9 u13
 have u21:=t fun p=>o1025 g u19 u5 p u13
 have u22:=t fun p=>o1026 g u19 p u6 u1
 have u23:=f fun p=>o337 g p u20 u12
 have u24:=f fun p=>o560 g u21 a1 p
 have u25:=f fun p=>o260 g u17 p u24
 have u26:=f fun p=>o1443 g u16 p u24 a2
 have u27:=t fun p=>o881 g u18 p u25 a2
 have u28:=t fun p=>o696 g p u18 a0 u26
 have u29:=t fun p=>o793 g p u18 a0 u26
 have u30:=f fun p=>o433 g p u8 u27
 have u31:=t fun p=>o965 g u29 p u5 u4
 have u32:=t fun p=>o929 g u28 p u23 u30
 o298 g u32 u31 u22
private lemma r44 (g:Ctx):T g 6 8 13→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a1
 have u10:=t fun p=>r17 g p a1
 have u11:=t fun p=>r34 g p a1
 have u12:=f fun p=>r42 g p a0 a1
 have u13:=t fun p=>r43 g p a0 a1
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=f fun p=>o200 g u0 u5 p
 have u16:=f fun p=>o583 g u6 p u9
 have u17:=t fun p=>o1260 g u11 p u8 u5
 have u18:=t fun p=>o1262 g u11 p u0 u5
 have u19:=f fun p=>o550 g u11 u13 p
 have u20:=t fun p=>o1269 g u11 u13 u12 p
 have u21:=f fun p=>o196 g u14 u1 p
 have u22:=f fun p=>o199 g u15 u5 p
 have u23:=t fun p=>o1270 g u11 u13 p u16
 have u24:=f fun p=>o371 g u10 p u17
 have u25:=f fun p=>o374 g u10 p u18
 have u26:=t fun p=>o817 g p u19 u2 a1
 have u27:=f fun p=>o381 g u10 p u23
 have u28:=t fun p=>o857 g u25 u12 u21 p
 have u29:=f fun p=>o1128 g p u25 u12 u22
 have u30:=f fun p=>o102 g u27 u12 p
 have u31:=t fun p=>o1448 g u28 p u2 a1
 have u32:=t fun p=>o729 g u4 p u30 u21
 have u33:=f fun p=>o559 g p u20 u31
 have u34:=f fun p=>o62 g u32 p u7
 have u35:=t fun p=>o842 g u24 p u33 u21
 have u36:=f fun p=>o1025 g p u7 u33 u21
 have u37:=t fun p=>o740 g u4 u36 u29 p
 have u38:=t fun p=>o1001 g u26 u4 u36 p
 have u39:=t fun p=>o1403 g u3 u37 p a1
 have u40:=t fun p=>o1453 g u37 p u2 a1
 have u41:=f fun p=>o512 g u35 p u39
 o1183 g u38 u40 u34 u41
private lemma r45 (g:Ctx):F g 5 6 8→T g 2 11 12→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1469 g p
 have u2:=f fun p=>r44 g p a2
 have u3:=t fun p=>o1074 g a1 u1 a0 p
 have u4:=t fun p=>o830 g u1 a0 u2 p
 have u5:=f fun p=>o212 g u3 p u2
 o1449 g u4 u5 u0 a2
private lemma r46 (g:Ctx):F g 2 3 9→T g 6 8 10→T g 0 1 2→T g 1 11 12→F g 4 5 6→T g 5 6 12→T g 2 3 5→T g 2 3 7→F g 13 14 15→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r17 g p a8
 have u8:=t fun p=>r34 g p a8
 have u9:=f fun p=>r44 g p a8
 have u10:=t fun p=>o739 g u3 a0 a9 p
 have u11:=t fun p=>o740 g u3 a0 a9 p
 have u12:=t fun p=>o1001 g a3 u3 a0 p
 have u13:=t fun p=>o1260 g u8 p u6 u4
 have u14:=f fun p=>o201 g u0 u9 p
 have u15:=f fun p=>o206 g a1 p u9
 have u16:=t fun p=>o1297 g u8 u10 a4 p
 have u17:=t fun p=>o1381 g u2 u10 p u1
 have u18:=t fun p=>o1403 g u2 u11 p a8
 have u19:=t fun p=>o1453 g u11 p u1 a8
 have u20:=f fun p=>o371 g u7 p u13
 have u21:=t fun p=>o1376 g u2 u10 u14 p
 have u22:=t fun p=>o1380 g u2 u10 u15 p
 have u23:=t fun p=>o189 g u16 u18 p
 have u24:=t fun p=>o1185 g u12 u19 p u9
 have u25:=t fun p=>o1181 g u12 u19 u20 p
 have u26:=f fun p=>o514 g u13 p u21
 have u27:=f fun p=>o395 g p u24 a1
 have u28:=t fun p=>o1106 g u24 a1 u20 p
 have u29:=f fun p=>o419 g p u25 u23
 have u30:=t fun p=>o1184 g u12 u19 p u26
 have u31:=t fun p=>o1000 g a3 u3 u27 p
 have u32:=f fun p=>o521 g u28 p u22
 have u33:=t fun p=>o748 g p u29 a4 u5
 have u34:=f fun p=>o384 g a6 u30 p
 have u35:=t fun p=>o1179 g u31 u17 p u32
 have u36:=f fun p=>o295 g a2 u33 p
 have u37:=t fun p=>o1326 g a5 u17 u34 p
 have u38:=t fun p=>o1029 g a6 u35 u36 p
 o542 g u38 u37 u22
private lemma r47 (g:Ctx):T g 9 11 12→F g 3 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a2
 have u10:=t fun p=>r17 g p a2
 have u11:=t fun p=>r34 g p a2
 have u12:=f fun p=>r44 g p a2
 have u13:=f fun p=>o445 g p u3 a0
 have u14:=f fun p=>o528 g p u3 a0
 have u15:=f fun p=>o575 g u3 a0 p
 have u16:=f fun p=>o576 g u3 a0 p
 have u17:=f fun p=>o583 g u7 p u9
 have u18:=t fun p=>o1260 g u11 p u8 u5
 have u19:=t fun p=>o1262 g u11 p u0 u5
 have u20:=t fun p=>o712 g p u15 u2 a2
 have u21:=t fun p=>o817 g p u15 u2 a2
 have u22:=t fun p=>o841 g p u15 u2 a2
 have u23:=t fun p=>o883 g p u15 u2 a2
 have u24:=f fun p=>o286 g u16 u2 p
 have u25:=t fun p=>o1349 g u3 a0 p u17
 have u26:=f fun p=>o371 g u10 p u18
 have u27:=f fun p=>o374 g u10 p u19
 have u28:=t fun p=>r45 g p u22 a2
 have u29:=t fun p=>o881 g a1 p u24 a2
 have u30:=t fun p=>o177 g u28 u25 p
 have u31:=f fun p=>o475 g p u28 u25
 have u32:=f fun p=>o502 g p u28 u25
 have u33:=t fun p=>o1283 g u11 u29 p u12
 have u34:=t fun p=>o176 g u30 u25 p
 have u35:=t fun p=>o727 g u4 p u31 u6
 have u36:=t fun p=>o847 g u26 u32 u6 p
 have u37:=t fun p=>o1164 g u23 u26 u32 p
 have u38:=f fun p=>o422 g p u33 u25
 have u39:=f fun p=>o388 g u35 p u34
 have u40:=t fun p=>o1413 g u36 u0 u1 p
 have u41:=t fun p=>o1420 g u36 p u2 a2
 have u42:=f fun p=>o116 g u39 u8 p
 have u43:=t fun p=>o1448 g u40 p u2 a2
 have u44:=f fun p=>o211 g p u41 u12
 have u45:=t fun p=>o735 g u4 p u42 u1
 have u46:=t fun p=>r22 g p u18 u14 u25 u27 u23 u43 a1
 have u47:=t fun p=>r46 g p u25 u46 u21 u32 u37 u35 u45 a2 a1
 have u48:=t fun p=>o70 g p u13 u47
 have u49:=t fun p=>o1022 g u47 p u32 u6
 have u50:=f fun p=>o395 g u48 p u25
 have u51:=f fun p=>o294 g u46 p u49
 have u52:=f fun p=>o320 g p u49 u18
 have u53:=t fun p=>o1009 g u21 p u50 u44
 have u54:=f fun p=>o964 g p u51 u38 u14
 have u55:=f fun p=>o911 g p u53 u52 u38
 have u56:=t fun p=>o646 g u55 u54 a1 p
 have u57:=t fun p=>o950 g u20 u55 u54 p
 have u58:=t fun p=>o1453 g u56 p u2 a2
 o406 g u47 u57 u58
private lemma r48 (g:Ctx):F g 2 4 6→F g 3 6 8→F g 13 14 15→F g 0 2 4→F g 3 9 11→F g 4 6 9→F g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>r44 g p a2
 have u2:=f fun p=>r47 g p a4 a2
 have u3:=f fun p=>o931 g p a3 a0 a5
 have u4:=f fun p=>o964 g p a6 a0 a5
 have u5:=f fun p=>o943 g p u3 a4 u2
 have u6:=t fun p=>o644 g p u4 a4 u2
 have u7:=t fun p=>o664 g u5 p u0 a2
 have u8:=f fun p=>o911 g u6 p a3 a0
 o1012 g u7 u8 a1 u1
private lemma r49 (g:Ctx):F g 4 6 8→F g 2 4 9→F g 1 2 4→F g 13 14 15→T g 9 12 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=t fun p=>r17 g p a3
 have u4:=t fun p=>r34 g p a3
 have u5:=f fun p=>r44 g p a3
 have u6:=t fun p=>o1262 g u4 p u0 u2
 have u7:=f fun p=>o1287 g p a4 a0 u5
 have u8:=f fun p=>o374 g u3 p u6
 have u9:=f fun p=>o989 g p a2 a1 u7
 have u10:=f fun p=>o1190 g p u8 a0 u5
 o798 g u9 u10 u1 a3
private lemma r50 (g:Ctx):F g 11 12 15→F g 1 2 4→F g 2 4 9→F g 3 9 11→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1466 g p
 have u1:=f fun p=>o1467 g p
 have u2:=f fun p=>o1469 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>o696 g p a3 a4 a0
 have u5:=t fun p=>o756 g a1 a2 p a4
 have u6:=t fun p=>o793 g p a3 a4 a0
 have u7:=t fun p=>o929 g u4 p a1 a2
 have u8:=t fun p=>o1260 g u5 p u3 u0
 have u9:=t fun p=>o965 g u6 p u2 u1
 r8 g u9 u8 a1 u7
private lemma r51 (g:Ctx):F g 4 5 6→F g 3 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r0 g p a2
 have u9:=t fun p=>r17 g p a2
 have u10:=t fun p=>r34 g p a2
 have u11:=f fun p=>r44 g p a2
 have u12:=f fun p=>r47 g p a1 a2
 have u13:=f fun p=>o126 g p u2 a1
 have u14:=f fun p=>o148 g a0 u5 p
 have u15:=f fun p=>o583 g u6 p u8
 have u16:=t fun p=>o1260 g u10 p u7 u4
 have u17:=f fun p=>o134 g a1 u12 p
 have u18:=t fun p=>o737 g u3 p a1 u12
 have u19:=f fun p=>o127 g p u2 u13
 have u20:=f fun p=>o147 g u14 u5 p
 have u21:=f fun p=>o371 g u9 p u16
 have u22:=t fun p=>o882 g u17 p u1 a2
 have u23:=t fun p=>o1022 g u18 p a0 u5
 have u24:=t fun p=>o71 g p u19 u18
 have u25:=t fun p=>o844 g u21 a0 u5 p
 have u26:=t fun p=>o847 g u21 a0 u5 p
 have u27:=f fun p=>o320 g p u23 u16
 have u28:=f fun p=>o336 g p u23 u16
 have u29:=t fun p=>o1353 g u25 u0 u4 p
 have u30:=t fun p=>o1363 g u25 u22 u0 p
 have u31:=t fun p=>o1417 g u26 u11 p a2
 have u32:=t fun p=>o252 g u15 p u29
 have u33:=f fun p=>o449 g p u30 u31
 have u34:=f fun p=>o1047 g p u10 u33 u4
 have u35:=t fun p=>r49 g p u34 u28 a2 u22
 have u36:=t fun p=>r50 g p u28 u34 a1 u12
 have u37:=t fun p=>o1454 g u32 u36 p a2
 have u38:=f fun p=>o586 g u6 p u37
 have u39:=t fun p=>o1365 g u25 u22 p u38
 have u40:=f fun p=>o395 g u24 p u39
 have u41:=f fun p=>o422 g p u35 u39
 r48 g u41 u40 a2 u27 a1 u20 u28
private lemma r52 (g:Ctx):F g 1 2 5→T g 4 5 6→F g 13 14 15→F g 6 8 10→T g 9 12 13→F g 5 6 12→False:=
 fun a0 a1 a2 a3 a4 _a5=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o499 g a1 u0 p
 have u6:=f fun p=>o229 g u3 p u1
 have u7:=t fun p=>o763 g a0 u4 u2 p
 have u8:=t fun p=>o766 g a0 u4 u2 p
 have u9:=f fun p=>o203 g u5 u6 p
 have u10:=t fun p=>o1365 g u7 a4 a3 p
 have u11:=t fun p=>o767 g a0 u4 p u9
 have u12:=f fun p=>o586 g u3 u10 p
 have u13:=f fun p=>o506 g a1 u11 p
 o1418 g u8 u13 u12 a2
private lemma r53 (g:Ctx):F g 8 10 13→F g 3 9 11→F g 13 14 15→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=f fun p=>r44 g p a2
 have u12:=f fun p=>r47 g p a1 a2
 have u13:=t fun p=>r51 g p a1 a2
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=f fun p=>o86 g u9 u7 p
 have u16:=f fun p=>o207 g u11 a0 p
 have u17:=f fun p=>o134 g a1 u12 p
 have u18:=t fun p=>o737 g u5 p a1 u12
 have u19:=f fun p=>o196 g u14 u1 p
 have u20:=t fun p=>o882 g u17 p u3 a2
 have u21:=t fun p=>o67 g p u15 u18
 have u22:=t fun p=>o1026 g u18 p u10 u1
 have u23:=t fun p=>o1025 g u18 u9 p u19
 have u24:=f fun p=>o383 g u21 p u2
 have u25:=f fun p=>o502 g u13 u23 p
 have u26:=f fun p=>o1360 g u4 p u25 a0
 have u27:=f fun p=>o1365 g p u20 u25 a0
 have u28:=f fun p=>o136 g a1 u26 p
 have u29:=t fun p=>o763 g p u9 u7 u27
 have u30:=f fun p=>o1069 g p u9 u7 u27
 have u31:=f fun p=>o298 g p u29 u22
 have u32:=f fun p=>o31 g u5 u30 p
 have u33:=t fun p=>o747 g u5 u30 p u3
 have u34:=t fun p=>o623 g u31 u5 u30 p
 have u35:=t fun p=>o636 g u31 u32 p u3
 have u36:=t fun p=>o1192 g u33 u24 u7 p
 have u37:=t fun p=>o1193 g u33 u24 p u16
 have u38:=t fun p=>o1243 g u34 a1 u26 p
 have u39:=t fun p=>o1245 g u34 u28 p a2
 have u40:=f fun p=>o507 g u13 u37 p
 have u41:=t fun p=>o1385 g u36 u39 u25 p
 have u42:=f fun p=>o536 g p u8 u41
 have u43:=f fun p=>o588 g u8 u41 p
 have u44:=f fun p=>o1255 g u13 p u42 u6
 have u45:=f fun p=>o1410 g p u38 u40 u43
 o1093 g u35 u9 u44 u45
private lemma r54 (g:Ctx):F g 3 9 11→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=f fun p=>r44 g p a1
 have u10:=f fun p=>r47 g p a0 a1
 have u11:=t fun p=>r51 g p a0 a1
 have u12:=t fun p=>r53 g p a0 a1
 have u13:=f fun p=>o293 g u2 a1 p
 have u14:=f fun p=>o126 g p u3 a0
 have u15:=f fun p=>o200 g u0 u5 p
 have u16:=f fun p=>o229 g u6 p u5
 have u17:=f fun p=>o134 g a0 u10 p
 have u18:=t fun p=>o737 g u4 p a0 u10
 have u19:=f fun p=>o209 g p u12 u9
 have u20:=f fun p=>o535 g p u6 u12
 have u21:=f fun p=>o586 g u6 u12 p
 have u22:=f fun p=>o292 g u13 a1 p
 have u23:=f fun p=>o127 g p u3 u14
 have u24:=f fun p=>o203 g u15 u16 p
 have u25:=t fun p=>o1421 g u6 u12 u16 p
 have u26:=f fun p=>o133 g u17 u10 p
 have u27:=t fun p=>o882 g u17 p u2 a1
 have u28:=t fun p=>o1026 g u18 p u8 u1
 have u29:=f fun p=>o1255 g u11 p u20 u5
 have u30:=t fun p=>o880 g a0 u10 p u22
 have u31:=f fun p=>o128 g u23 u17 p
 have u32:=f fun p=>o1455 g u25 p u21 a1
 have u33:=t fun p=>o878 g u31 p u2 a1
 have u34:=f fun p=>o289 g u32 a1 p
 have u35:=f fun p=>o510 g u11 p u33
 have u36:=t fun p=>r52 g p u11 a1 u19 u27 u35
 have u37:=f fun p=>o298 g p u36 u28
 have u38:=t fun p=>o617 g u37 u4 p u26
 have u39:=t fun p=>o1052 g u38 u7 p u24
 have u40:=f fun p=>o506 g u11 u39 p
 have u41:=f fun p=>o1380 g u3 p u40 u21
 have u42:=f fun p=>o1387 g p u30 u40 u21
 have u43:=f fun p=>o1244 g p a0 u41 u34
 have u44:=f fun p=>o1070 g p u7 u29 u42
 o623 g u37 u4 u44 u43
private lemma r55 (g:Ctx):T g 8 10 13→F g 6 8 10→T g 4 5 6→T g 9 12 13→F g 13 14 15→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r0 g p a4
 have u11:=t fun p=>r10 g a1 p a4
 have u12:=t fun p=>r34 g p a4
 have u13:=t fun p=>r54 g p a4
 have u14:=f fun p=>o499 g a2 u2 p
 have u15:=f fun p=>o229 g u7 p u6
 have u16:=f fun p=>o447 g p u7 a0
 have u17:=f fun p=>o488 g p u7 a0
 have u18:=f fun p=>o535 g p u7 a0
 have u19:=f fun p=>o586 g u7 a0 p
 have u20:=f fun p=>o583 g u7 p u10
 have u21:=t fun p=>o1262 g u12 p u0 u6
 have u22:=t fun p=>o1134 g u13 p u9 u6
 have u23:=f fun p=>o203 g u14 u15 p
 have u24:=t fun p=>o1421 g u7 a0 u15 p
 have u25:=f fun p=>o1043 g p u13 u16 u6
 have u26:=t fun p=>o735 g u5 p u17 u1
 have u27:=f fun p=>o1255 g a2 p u18 u6
 have u28:=f fun p=>o1259 g p u4 u18 u6
 have u29:=f fun p=>o1349 g u4 p a1 u20
 have u30:=f fun p=>o374 g u11 p u21
 have u31:=f fun p=>o1455 g u24 p u19 a4
 have u32:=t fun p=>o65 g u26 u22 p
 have u33:=t fun p=>o909 g u29 p u3 a4
 have u34:=t fun p=>o835 g u8 u27 p u31
 have u35:=t fun p=>o223 g u34 u33 p
 have u36:=f fun p=>o510 g a2 p u35
 have u37:=t fun p=>r52 g p a2 a4 a1 a3 u36
 have u38:=t fun p=>o21 g u5 p u37
 have u39:=f fun p=>o298 g p u37 u32
 have u40:=f fun p=>o353 g u38 p u2
 have u41:=t fun p=>o615 g u39 u5 u25 p
 have u42:=t fun p=>o1133 g u13 u40 p u23
 have u43:=t fun p=>o1234 g u41 u30 u28 p
 have u44:=f fun p=>o506 g a2 u42 p
 o1418 g u43 u44 u19 a4
private lemma r56 (g:Ctx):F g 6 9 12→T g 3 9 11→False:=
 fun a0 a1=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>o763 g p u5 u3 a0
 have u8:=t fun p=>o1134 g a1 p u6 u2
 have u9:=t fun p=>o21 g u1 p u7
 have u10:=t fun p=>o45 g u9 u8 p
 have u11:=f fun p=>o353 g u9 p u0
 have u12:=t fun p=>o956 g u9 u8 u1 p
 have u13:=t fun p=>o44 g u10 u8 p
 have u14:=f fun p=>o1162 g p u11 u3 a0
 have u15:=t fun p=>o65 g u12 u8 p
 have u16:=t fun p=>o39 g u7 u13 p
 have u17:=f fun p=>o298 g p u7 u15
 have u18:=f fun p=>o348 g u16 p u4
 have u19:=t fun p=>o612 g u17 u1 p u14
 o1043 g u19 a1 u18 u2
private lemma r57 (g:Ctx):T g 9 12 13→F g 3 6 11→T g 3 9 15→F g 13 14 15→T g 2 3 6→T g 3 9 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1470 g p
 have u5:=t fun p=>r0 g p a3
 have u6:=t fun p=>r17 g p a3
 have u7:=t fun p=>r34 g p a3
 have u8:=f fun p=>r44 g p a3
 have u9:=t fun p=>r54 g p a3
 have u10:=f fun p=>o230 g u3 p u2
 have u11:=f fun p=>o583 g u3 p u5
 have u12:=t fun p=>o1260 g u7 p u4 u2
 have u13:=t fun p=>o1185 g a5 a0 p u8
 have u14:=t fun p=>r56 g p u9
 have u15:=f fun p=>o371 g u6 p u12
 have u16:=f fun p=>o395 g a4 u13 p
 have u17:=f fun p=>o1349 g u1 p u16 u11
 have u18:=t fun p=>o1355 g u14 u16 u10 p
 have u19:=t fun p=>o1365 g u14 a0 u16 p
 have u20:=t fun p=>o909 g u17 p u0 a3
 have u21:=f fun p=>o586 g u3 u19 p
 have u22:=f fun p=>r55 g u19 u16 p a0 a3
 have u23:=f fun p=>o1454 g u18 p u21 a3
 have u24:=t fun p=>o1125 g u9 u15 u22 p
 have u25:=t fun p=>o1236 g a2 a1 p u23
 o563 g u24 u25 u20
private lemma r58 (g:Ctx):F g 4 5 6→F g 3 6 11→F g 13 14 15→T g 3 9 15→T g 6 12 13→F g 5 8 10→T g 11 12 13→T g 3 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>r0 g p a2
 have u5:=t fun p=>r17 g p a2
 have u6:=t fun p=>r34 g p a2
 have u7:=t fun p=>r51 g a0 p a2
 have u8:=f fun p=>o583 g u2 p u4
 have u9:=t fun p=>o1260 g u6 p u3 u1
 have u10:=t fun p=>r56 g p u7
 have u11:=f fun p=>o371 g u5 p u9
 have u12:=t fun p=>o1353 g u10 u0 u1 p
 have u13:=t fun p=>o1125 g u7 u11 a0 p
 have u14:=t fun p=>o1159 g a7 u11 a0 p
 have u15:=t fun p=>o252 g u8 p u12
 have u16:=f fun p=>o563 g u13 p a6
 have u17:=t fun p=>o1327 g u14 a4 a5 p
 have u18:=t fun p=>o1236 g a3 a1 u16 p
 have u19:=f fun p=>o586 g u2 u17 p
 o1454 g u15 u18 u19 a2
private lemma r59 (g:Ctx):T g 1 2 5→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a1
 have u10:=t fun p=>r17 g p a1
 have u11:=t fun p=>r29 g a0 p a1
 have u12:=f fun p=>r44 g p a1
 have u13:=t fun p=>r54 g p a1
 have u14:=t fun p=>o21 g u3 p a0
 have u15:=t fun p=>o23 g u3 p a0
 have u16:=f fun p=>o200 g u0 u4 p
 have u17:=f fun p=>o229 g u6 p u4
 have u18:=f fun p=>o191 g u8 u4 p
 have u19:=f fun p=>o583 g u6 p u9
 have u20:=t fun p=>o1260 g u11 p u8 u4
 have u21:=t fun p=>o1134 g u13 p u8 u4
 have u22:=f fun p=>o353 g u14 p u1
 have u23:=f fun p=>o1021 g u15 p u7 u5
 have u24:=f fun p=>o203 g u16 u17 p
 have u25:=f fun p=>o190 g u18 u4 p
 have u26:=f fun p=>o371 g u10 p u20
 have u27:=t fun p=>o45 g u14 u21 p
 have u28:=t fun p=>o66 g u15 u21 p
 have u29:=f fun p=>o112 g u23 u5 p
 have u30:=t fun p=>o1133 g u13 u22 p u24
 have u31:=t fun p=>o1126 g u13 u26 p u25
 have u32:=t fun p=>o44 g u27 u21 p
 have u33:=t fun p=>o65 g u28 u21 p
 have u34:=t fun p=>o39 g a0 u32 p
 have u35:=f fun p=>o298 g p a0 u33
 have u36:=f fun p=>o348 g u34 p u6
 have u37:=t fun p=>o608 g u35 u3 p u29
 have u38:=f fun p=>o1039 g u15 p u36 u4
 have u39:=f fun p=>o1043 g p u13 u36 u4
 have u40:=f fun p=>o1041 g u37 p u36 u4
 have u41:=t fun p=>o120 g u38 p u13
 have u42:=t fun p=>o612 g u35 u3 u39 p
 have u43:=t fun p=>o615 g u35 u3 u39 p
 have u44:=t fun p=>o1235 g u43 u22 u5 p
 have u45:=t fun p=>o1240 g u43 p u2 a1
 have u46:=f fun p=>r57 g p u40 u43 a1 u37 u42
 have u47:=t fun p=>o1417 g u44 u12 p a1
 have u48:=t fun p=>o1420 g u44 p u2 a1
 have u49:=t fun p=>o711 g p u46 u2 a1
 have u50:=f fun p=>o519 g u31 p u47
 have u51:=t fun p=>o946 g u49 u35 u3 p
 have u52:=t fun p=>o1079 g u51 u45 p u50
 have u53:=t fun p=>o1081 g u51 u45 u36 p
 have u54:=f fun p=>o342 g a0 u52 p
 have u55:=f fun p=>o539 g p u53 u47
 have u56:=f fun p=>o176 g u30 p u54
 have u57:=f fun p=>o1317 g u41 p u54 u19
 have u58:=t fun p=>o909 g u57 p u2 a1
 have u59:=t fun p=>r58 g p u40 a1 u43 u48 u54 u58 u42
 have u60:=f fun p=>o506 g u59 u30 p
 have u61:=f fun p=>o1255 g u59 p u55 u4
 have u62:=t fun p=>o1418 g u44 u60 p a1
 have u63:=t fun p=>o1070 g u51 u7 u61 p
 have u64:=f fun p=>o586 g u6 p u62
 o1368 g u63 u58 u56 u64
private lemma r60 (g:Ctx):T g 4 5 6→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1467 g p
 have u2:=f fun p=>o1469 g p
 have u3:=f fun p=>r44 g p a1
 have u4:=f fun p=>r59 g p a1
 have u5:=t fun p=>o762 g u4 u2 p u3
 have u6:=t fun p=>o766 g u4 u2 u1 p
 have u7:=f fun p=>o502 g a0 u5 p
 have u8:=t fun p=>o1420 g u6 p u0 a1
 have u9:=f fun p=>o510 g a0 p u8
 have u10:=f fun p=>o994 g p u4 u2 u9
 have u11:=f fun p=>r52 g u4 a0 a1 u7 p u9
 o816 g u10 u11 u0 a1
private lemma r61 (g:Ctx):F g 9 12 13→F g 13 14 15→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r17 g p a1
 have u10:=t fun p=>r34 g p a1
 have u11:=f fun p=>r44 g p a1
 have u12:=t fun p=>r54 g p a1
 have u13:=f fun p=>r59 g p a1
 have u14:=f fun p=>r60 g p a1
 have u15:=t fun p=>o816 g p a0 u2 a1
 have u16:=f fun p=>o229 g u6 p u4
 have u17:=f fun p=>o191 g u8 u4 p
 have u18:=t fun p=>o1260 g u10 p u8 u4
 have u19:=t fun p=>o1262 g u10 p u0 u4
 have u20:=t fun p=>o629 g p u13 u7 u5
 have u21:=t fun p=>o766 g u13 u7 u5 p
 have u22:=t fun p=>o772 g u13 p u8 u1
 have u23:=t fun p=>o994 g u15 u13 u7 p
 have u24:=f fun p=>o190 g u17 u4 p
 have u25:=f fun p=>o192 g u17 u16 p
 have u26:=f fun p=>o371 g u9 p u18
 have u27:=f fun p=>o374 g u9 p u19
 have u28:=t fun p=>o1417 g u21 u11 p a1
 have u29:=t fun p=>o1420 g u21 p u2 a1
 have u30:=t fun p=>o1126 g u12 u26 p u24
 have u31:=t fun p=>o1127 g u12 u26 p u25
 have u32:=f fun p=>o95 g u27 u14 p
 have u33:=t fun p=>o187 g u23 u29 p
 have u34:=t fun p=>o1325 g u23 u29 u8 p
 have u35:=t fun p=>o727 g u3 p u32 u5
 have u36:=f fun p=>o539 g p u34 u28
 have u37:=t fun p=>o64 g u35 u22 p
 have u38:=t fun p=>o1129 g u12 p u36 u4
 have u39:=t fun p=>o58 g u37 u38 p
 have u40:=f fun p=>o295 g u20 p u39
 have u41:=t fun p=>o748 g u40 p u14 u5
 have u42:=f fun p=>o412 g u41 u30 p
 have u43:=f fun p=>o415 g u41 u31 p
 have u44:=t fun p=>o1327 g u23 u29 u42 p
 have u45:=f fun p=>o185 g u33 p u43
 have u46:=f fun p=>o586 g u6 u44 p
 o1418 g u21 u45 u46 a1
private lemma r62 (g:Ctx):F g 13 14 15→False:=
 fun a0=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r0 g p a0
 have u10:=t fun p=>r17 g p a0
 have u11:=t fun p=>r34 g p a0
 have u12:=f fun p=>r44 g p a0
 have u13:=t fun p=>r54 g p a0
 have u14:=f fun p=>r59 g p a0
 have u15:=f fun p=>r60 g p a0
 have u16:=t fun p=>r61 g p a0
 have u17:=f fun p=>o293 g u2 a0 p
 have u18:=f fun p=>o229 g u6 p u4
 have u19:=f fun p=>o191 g u8 u4 p
 have u20:=f fun p=>o583 g u6 p u9
 have u21:=t fun p=>o1260 g u11 p u8 u4
 have u22:=t fun p=>r56 g p u13
 have u23:=t fun p=>o629 g p u14 u7 u5
 have u24:=t fun p=>o766 g u14 u7 u5 p
 have u25:=f fun p=>o292 g u17 a0 p
 have u26:=f fun p=>o190 g u19 u4 p
 have u27:=f fun p=>o192 g u19 u18 p
 have u28:=f fun p=>o371 g u10 p u21
 have u29:=t fun p=>o1353 g u22 u0 u4 p
 have u30:=t fun p=>o1363 g u22 u16 u0 p
 have u31:=t fun p=>o1417 g u24 u12 p a0
 have u32:=t fun p=>o1125 g u13 u28 u15 p
 have u33:=t fun p=>o1126 g u13 u28 p u26
 have u34:=t fun p=>o1127 g u13 u28 p u27
 have u35:=t fun p=>o252 g u20 p u29
 have u36:=f fun p=>o449 g p u30 u31
 have u37:=f fun p=>o490 g p u30 u31
 have u38:=f fun p=>o539 g p u30 u31
 have u39:=t fun p=>o735 g u3 p u37 u1
 have u40:=t fun p=>o1129 g u13 p u38 u4
 have u41:=t fun p=>o58 g u39 u40 p
 have u42:=f fun p=>o295 g u23 p u41
 have u43:=t fun p=>o748 g u42 p u15 u5
 have u44:=f fun p=>o412 g u43 u33 p
 have u45:=f fun p=>o415 g u43 u34 p
 have u46:=f fun p=>o1044 g u43 p u36 u4
 have u47:=f fun p=>r36 g u43 p u34 u33
 have u48:=f fun p=>o1314 g u32 p u44 u20
 have u49:=t fun p=>o1365 g u22 u16 u47 p
 have u50:=t fun p=>o1419 g u24 u48 p u25
 have u51:=f fun p=>o586 g u6 u49 p
 have u52:=f fun p=>o1341 g p u50 u45 u51
 have u53:=f fun p=>o1454 g u35 p u51 a0
 o855 g u28 u46 u52 u53
private lemma r63 (g:Ctx):F g 3 4 5→T g 2 4 5→T g 6 9 14→T g 5 12 13→T g 6 9 15→T g 8 10 13→T g 3 9 13→F g 4 5 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1466 g p
 have u1:=f fun p=>o1467 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>r62 g p
 have u5:=t fun p=>o51 g p a0 a1
 have u6:=f fun p=>o418 g a1 p a3
 have u7:=t fun p=>o1187 g a6 a0 a7 p
 have u8:=t fun p=>o1125 g a8 a0 a7 p
 have u9:=t fun p=>r41 g a8 a5 p a0
 have u10:=t fun p=>r56 g p a8
 have u11:=t fun p=>o782 g p a0 a7 u1
 have u12:=f fun p=>o229 g u2 p u0
 have u13:=t fun p=>o236 g u2 a5 p
 have u14:=f fun p=>o369 g p u2 a5
 have u15:=f fun p=>o447 g p u2 a5
 have u16:=f fun p=>o535 g p u2 a5
 have u17:=f fun p=>o587 g u2 a5 p
 have u18:=f fun p=>o191 g u3 u0 p
 have u19:=f fun p=>o388 g u5 u9 p
 have u20:=f fun p=>o390 g u5 u9 p
 have u21:=f fun p=>o591 g u13 p u4
 have u22:=f fun p=>o973 g p a8 u14 u0
 have u23:=f fun p=>o1044 g a1 p u15 u0
 have u24:=t fun p=>o1129 g a8 p u16 u0
 have u25:=f fun p=>o192 g u18 u12 p
 have u26:=f fun p=>o179 g u7 p u20
 have u27:=f fun p=>o306 g p u11 u24
 have u28:=t fun p=>o1127 g a8 a0 p u25
 have u29:=f fun p=>o1383 g u10 p u26 u21
 have u30:=f fun p=>o415 g a1 u28 p
 have u31:=t fun p=>o647 g u27 u22 p u29
 have u32:=f fun p=>o185 g u7 p u30
 have u33:=t fun p=>o194 g u30 p a3
 have u34:=t fun p=>o1160 g u31 a0 u23 p
 have u35:=f fun p=>o1406 g a2 p u32 u17
 have u36:=f fun p=>o583 g u2 p u33
 have u37:=f fun p=>o1340 g u34 p u20 u21
 have u38:=t fun p=>o649 g u27 u22 p u35
 have u39:=f fun p=>o1314 g u8 p u19 u36
 have u40:=t fun p=>o1206 g u38 a0 u6 p
 have u41:=t fun p=>o1419 g a4 u39 u37 p
 o1345 g u40 u41 u30 u17
private lemma r64 (g:Ctx):F g 11 12 14→F g 6 11 12→F g 3 7 8→F g 4 6 11→F g 2 3 4→F g 1 4 9→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1300 g p a3 a1 a0
 have u3:=t fun p=>o805 g a5 p a6 a0
 have u4:=t fun p=>o722 g u0 a4 p u2
 o1113 g u4 u3 a2 u1
private lemma r65 (g:Ctx):T g 11 12 14→F g 5 8 13→F g 8 13 14→F g 1 2 5→F g 9 12 14→F g 4 6 12→F g 2 3 4→F g 0 2 3→F g 3 5 11→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1467 g p
 have u1:=f fun p=>o1469 g p
 have u2:=f fun p=>o1340 g p a0 a1 a2
 have u3:=f fun p=>o600 g a9 a0 p
 have u4:=f fun p=>o967 g p a3 u1 u0
 have u5:=t fun p=>o810 g u4 p a4 u3
 have u6:=f fun p=>o1141 g p u5 a8 u2
 have u7:=t fun p=>o667 g a7 a6 u6 p
 have u8:=f fun p=>o922 g p a7 a6 u6
 have u9:=t fun p=>o1307 g u7 a5 p u3
 have u10:=t fun p=>o662 g u8 p a4 u3
 have u11:=f fun p=>o1336 g p u9 a1 a2
 o994 g u10 a3 u1 u11
private lemma r66 (g:Ctx):F g 6 11 12→F g 4 6 11→F g 3 7 8→F g 2 3 4→F g 1 4 9→F g 11 12 14→T g 6 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>r64 g a5 a0 a2 a1 a3 a4 p
 o213 g a6 u0 a0
private lemma r67 (g:Ctx):T g 4 5 8→T g 5 9 12→T g 10 11 14→F g 12 13 15→T g 5 6 11→T g 6 9 12→F g 8 13 14→F g 1 2 5→F g 0 2 3→F g 3 5 11→T g 6 12 13→F g 4 6 9→F g 3 7 8→T g 3 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r62 g p
 have u7:=f fun p=>o115 g p a4 a9
 have u8:=f fun p=>o372 g p a13 a0
 have u9:=f fun p=>o456 g a13 a0 p
 have u10:=f fun p=>o457 g a13 a0 p
 have u11:=t fun p=>o181 g a4 u1 p
 have u12:=t fun p=>o1353 g a5 u0 u2 p
 have u13:=t fun p=>o1374 g a10 u0 u2 p
 have u14:=f fun p=>o967 g p a7 u5 u3
 have u15:=t fun p=>o668 g a8 p u7 u3
 have u16:=t fun p=>o665 g a8 u8 p a11
 have u17:=f fun p=>o1334 g a4 p u10 a6
 have u18:=f fun p=>o1338 g a1 p u10 a6
 have u19:=f fun p=>o1339 g p a2 u10 a6
 have u20:=f fun p=>o1337 g u11 p u10 a6
 have u21:=f fun p=>o601 g u13 p u6
 have u22:=f fun p=>o465 g u16 p a10
 have u23:=f fun p=>o1110 g u16 p a12 u2
 have u24:=f fun p=>o225 g u17 u21 p
 have u25:=f fun p=>r65 g p u10 a6 a7 u18 u22 u8 a8 a9 u12
 have u26:=t fun p=>o771 g a7 u5 p u24
 have u27:=t fun p=>r66 g p u23 a12 u8 u14 u25 a5
 have u28:=t fun p=>o186 g u26 a10 p
 have u29:=t fun p=>o1314 g a4 u27 u9 p
 have u30:=f fun p=>o583 g u4 u29 p
 have u31:=t fun p=>o194 g p u30 u28
 have u32:=f fun p=>o1456 g a2 p u30 a3
 have u33:=f fun p=>o392 g u15 p u31
 have u34:=t fun p=>o808 g u14 p u20 u32
 have u35:=f fun p=>o1306 g p u23 u17 u32
 have u36:=f fun p=>o1112 g p u34 u33 u19
 o667 g a8 u8 u36 u35
private lemma r68 (g:Ctx):T g 3 4 9→T g 2 4 6→F g 6 8 10→T g 3 6 8→F g 0 2 3→F g 8 13 14→F g 1 4 9→F g 11 14 15→T g 9 10 13→F g 3 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1466 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o470 g a0 p a8
 have u6:=t fun p=>o1346 g u2 u0 u1 p
 have u7:=f fun p=>o1113 g a0 p a9 u3
 have u8:=f fun p=>o230 g u4 p u3
 have u9:=t fun p=>o808 g a6 u7 p a7
 have u10:=f fun p=>o245 g u6 p u8
 have u11:=t fun p=>o1379 g u2 u9 p a5
 have u12:=t fun p=>o652 g p a6 u5 u10
 have u13:=f fun p=>o397 g p a3 u11
 have u14:=f fun p=>o424 g a1 p u11
 have u15:=f fun p=>o913 g u12 p a4 u13
 o801 g u15 u14 a2 u8
private lemma r69 (g:Ctx):T g 2 3 4→T g 3 4 5→T g 3 9 11→F g 2 7 8→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1466 g p
 have u1:=f fun p=>o1470 g p
 have u2:=f fun p=>o371 g a0 a1 p
 have u3:=f fun p=>o1036 g a0 p a3 u0
 have u4:=f fun p=>o1260 g p u2 u1 u0
 o106 g u3 u4 a2
private lemma r70 (g:Ctx):F g 11 14 15→F g 0 1 9→T g 9 12 13→T g 8 12 13→F g 8 13 14→T g 6 11 12→F g 3 7 8→F g 1 2 5→F g 2 3 4→F g 9 11 14→T g 4 9 11→T g 4 9 15→F g 4 6 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>o1470 g p
 have u5:=t fun p=>o660 g a1 p a9 a0
 have u6:=t fun p=>o1306 g a11 a12 p a0
 have u7:=f fun p=>o1113 g p a10 a6 u1
 have u8:=f fun p=>o191 g u4 u1 p
 have u9:=t fun p=>o976 g u5 u0 a8 p
 have u10:=t fun p=>o980 g u5 a7 u3 p
 have u11:=t fun p=>o721 g u0 a8 u7 p
 have u12:=f fun p=>o190 g u8 u1 p
 have u13:=f fun p=>o479 g p u10 a5
 have u14:=f fun p=>o563 g u10 a5 p
 have u15:=t fun p=>o1334 g u10 u6 p a4
 have u16:=t fun p=>o981 g u5 a7 p u12
 have u17:=t fun p=>o727 g u0 p u13 u2
 have u18:=t fun p=>o1290 g u11 a2 p u14
 have u19:=f fun p=>o440 g u16 p a3
 have u20:=f fun p=>o390 g u17 p u15
 o1144 g u9 u18 u20 u19
private lemma r71 (g:Ctx):F g 0 1 9→T g 6 11 12→T g 8 10 13→F g 1 2 5→F g 11 12 14→F g 12 13 15→T g 9 12 13→T g 8 12 13→F g 8 13 14→F g 2 3 4→F g 9 11 14→T g 4 9 11→T g 4 9 15→F g 4 6 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>o1356 g a1 u0 u1 p
 have u9:=t fun p=>o716 g u2 a9 p a13
 have u10:=t fun p=>o1262 g a11 p u0 u3
 have u11:=f fun p=>o229 g u5 p u3
 have u12:=f fun p=>o488 g p u5 a2
 have u13:=t fun p=>o765 g a3 u6 u4 p
 have u14:=f fun p=>o191 g u7 u3 p
 have u15:=f fun p=>o547 g p u8 a6
 have u16:=f fun p=>o458 g u9 u10 p
 have u17:=t fun p=>r70 g p a0 a6 a7 a8 a1 u12 a3 a9 a10 a11 a12 a13
 have u18:=f fun p=>o190 g u14 u3 p
 have u19:=t fun p=>o718 g u2 a9 p u15
 have u20:=t fun p=>o1392 g u13 u16 u11 p
 have u21:=f fun p=>o467 g u19 p a2
 have u22:=t fun p=>o1456 g u20 u17 p a5
 have u23:=f fun p=>o583 g u5 p u22
 have u24:=f fun p=>o1270 g a11 p u21 u23
 have u25:=t fun p=>o657 g a0 p u24 a4
 have u26:=t fun p=>o980 g u25 a3 u6 p
 have u27:=t fun p=>o981 g u25 a3 p u18
 have u28:=t fun p=>o1314 g u26 a1 p u23
 o439 g u27 u28 a2
private lemma r72 (g:Ctx):F g 11 12 14→F g 3 4 9→F g 1 2 5→T g 3 5 7→F g 2 3 4→F g 4 5 6→T g 8 10 13→T g 9 12 13→T g 6 9 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1462 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>o219 g a8 a7 p
 have u11:=f fun p=>o532 g p a8 a7
 have u12:=f fun p=>o580 g a8 a7 p
 have u13:=t fun p=>o1363 g a8 a7 u0 p
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=t fun p=>o246 g u2 a6 p
 have u16:=t fun p=>o720 g u4 a4 a1 p
 have u17:=t fun p=>o722 g u4 a4 a1 p
 have u18:=t fun p=>o723 g u4 a4 a1 p
 have u19:=f fun p=>o200 g u0 u5 p
 have u20:=f fun p=>o229 g u7 p u5
 have u21:=f fun p=>o230 g u7 p u5
 have u22:=f fun p=>o335 g p u7 a6
 have u23:=f fun p=>o488 g p u7 a6
 have u24:=f fun p=>o587 g u7 a6 p
 have u25:=t fun p=>o218 g u10 a7 p
 have u26:=t fun p=>o715 g u4 a4 p u11
 have u27:=f fun p=>o591 g u13 p u9
 have u28:=f fun p=>o196 g u14 u1 p
 have u29:=t fun p=>o249 g u15 a7 p
 have u30:=f fun p=>o203 g u19 u20 p
 have u31:=f fun p=>o1110 g u26 p u23 u5
 have u32:=t fun p=>o760 g a2 u8 p u28
 have u33:=t fun p=>o767 g a2 u8 p u30
 have u34:=t fun p=>o1300 g u17 u31 p a0
 have u35:=f fun p=>o558 g u32 p a6
 have u36:=t fun p=>o1263 g u16 p u35 u21
 have u37:=f fun p=>o461 g u26 u36 p
 have u38:=f fun p=>o1379 g u3 p u37 u27
 have u39:=t fun p=>r71 g p u34 a6 a2 a0 u12 a7 u29 u27 a4 u38 u16 u18 u31
 have u40:=t fun p=>o922 g u39 p a4 a1
 have u41:=f fun p=>o935 g u39 p u22 u5
 have u42:=f fun p=>o315 g u40 p a3
 have u43:=t fun p=>o727 g u4 u42 p u6
 have u44:=f fun p=>o478 g u43 u33 p
 have u45:=f fun p=>o481 g u43 p u25
 have u46:=t fun p=>o770 g a2 u8 u45 p
 have u47:=f fun p=>o1267 g u16 p a5 u45
 have u48:=f fun p=>o1412 g u46 p u44 u24
 o815 g u41 u47 a0 u48
private lemma r73 (g:Ctx):F g 3 4 9→T g 8 10 13→F g 1 2 5→T g 6 9 12→T g 3 4 5→F g 2 3 4→T g 3 5 7→F g 4 5 6→T g 9 12 13→F g 4 5 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=t fun p=>o219 g a3 a8 p
 have u10:=f fun p=>o532 g p a3 a8
 have u11:=f fun p=>o580 g a3 a8 p
 have u12:=t fun p=>r72 g p a0 a2 a6 a5 a7 a1 a8 a3
 have u13:=t fun p=>o1363 g a3 a8 u0 p
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=t fun p=>o720 g u3 a5 a0 p
 have u16:=t fun p=>o721 g u3 a5 a0 p
 have u17:=t fun p=>o1353 g a3 u0 u4 p
 have u18:=f fun p=>o230 g u6 p u4
 have u19:=f fun p=>o488 g p u6 a1
 have u20:=t fun p=>o218 g u9 a8 p
 have u21:=t fun p=>o715 g u3 a5 p u10
 have u22:=f fun p=>o576 g u2 p u12
 have u23:=f fun p=>o591 g u13 p u8
 have u24:=f fun p=>o196 g u14 u1 p
 have u25:=t fun p=>o156 g a9 p u16
 have u26:=f fun p=>o570 g p u17 u12
 have u27:=f fun p=>o600 g u17 u12 p
 have u28:=t fun p=>o1434 g u17 u12 u18 p
 have u29:=f fun p=>o1108 g a4 p u19 u4
 have u30:=f fun p=>o1110 g u21 p u19 u4
 have u31:=t fun p=>o760 g a2 u7 p u24
 have u32:=t fun p=>o1285 g u16 a8 u29 p
 have u33:=t fun p=>o1288 g u16 a8 u30 p
 have u34:=f fun p=>o558 g u31 p a1
 have u35:=t fun p=>o1263 g u15 p u34 u18
 have u36:=f fun p=>o461 g u21 u35 p
 have u37:=f fun p=>o1383 g a3 p u36 u23
 have u38:=f fun p=>o1386 g p u12 u36 u23
 have u39:=t fun p=>o768 g a2 u7 p u38
 have u40:=f fun p=>o480 g p u39 u33
 have u41:=t fun p=>o727 g u3 p u40 u5
 have u42:=f fun p=>o315 g p u41 a6
 have u43:=f fun p=>o393 g u41 p u32
 have u44:=f fun p=>o922 g p u42 a5 a0
 have u45:=f fun p=>r67 g p u25 u28 u11 u39 a3 u23 a2 u42 u43 u20 u10 u19 a4
 have u46:=t fun p=>o662 g u44 p u37 u27
 have u47:=t fun p=>o1261 g u15 u45 p u18
 have u48:=t fun p=>o49 g p u22 u46
 have u49:=f fun p=>o439 g p u47 a1
 o981 g u48 a2 u49 u26
private lemma r74 (g:Ctx):F g 6 11 12→F g 6 8 10→T g 3 6 8→T g 6 9 12→F g 8 13 14→T g 3 5 7→F g 4 9 12→F g 3 7 8→F g 4 9 11→F g 1 2 4→F g 4 6 11→F g 2 3 4→F g 1 2 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _a11 a12=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o213 g a3 p a0
 have u7:=t fun p=>o751 g a9 p a10 a0
 have u8:=t fun p=>o1353 g a3 u0 u2 p
 have u9:=f fun p=>o230 g u4 p u2
 have u10:=t fun p=>o768 g a12 u5 p a0
 have u11:=f fun p=>o967 g p a12 u5 u3
 have u12:=f fun p=>o1115 g p u10 a7 u2
 have u13:=t fun p=>o653 g p u11 a8 u6
 have u14:=t fun p=>o805 g u11 a8 u6 p
 have u15:=t fun p=>o727 g u1 p u12 u3
 have u16:=f fun p=>o600 g u8 u14 p
 have u17:=f fun p=>o315 g p u15 a5
 have u18:=t fun p=>o810 g u11 a6 p u16
 have u19:=t fun p=>o1383 g a3 u18 p a4
 have u20:=f fun p=>o397 g p a2 u19
 have u21:=f fun p=>o424 g u7 p u19
 have u22:=f fun p=>o913 g u13 p u17 u20
 o801 g u22 u21 a1 u9
private lemma r75 (g:Ctx):T g 11 12 14→F g 6 8 10→T g 3 5 7→T g 3 4 6→T g 3 6 8→T g 5 6 8→F g 4 9 11→F g 1 4 9→F g 8 13 14→T g 6 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=t fun p=>o1386 g a9 a0 p a8
 have u6:=f fun p=>o576 g u0 p a0
 have u7:=f fun p=>o230 g u4 p u2
 have u8:=f fun p=>o397 g p a4 u5
 have u9:=f fun p=>o461 g a3 p u5
 have u10:=f fun p=>o476 g p a5 u5
 have u11:=t fun p=>o653 g p a7 a6 u6
 have u12:=t fun p=>o801 g p u9 a1 u7
 have u13:=t fun p=>o727 g u1 p u10 u3
 have u14:=t fun p=>o913 g u11 u12 p u8
 o315 g u14 u13 a2
private lemma r76 (g:Ctx):T g 8 10 13→F g 1 2 5→T g 9 12 13→F g 4 5 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1462 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r56 g p a4
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=t fun p=>o246 g u2 a0 p
 have u14:=f fun p=>o200 g u0 u5 p
 have u15:=t fun p=>o1137 g a4 p u0 u5
 have u16:=f fun p=>o229 g u7 p u5
 have u17:=f fun p=>o230 g u7 p u5
 have u18:=t fun p=>o236 g u7 a0 p
 have u19:=f fun p=>o447 g p u7 a0
 have u20:=f fun p=>o488 g p u7 a0
 have u21:=f fun p=>o535 g p u7 a0
 have u22:=f fun p=>o86 g u8 u6 p
 have u23:=t fun p=>o629 g p a1 u8 u6
 have u24:=t fun p=>o764 g a1 u8 u6 p
 have u25:=t fun p=>o765 g a1 u8 u6 p
 have u26:=t fun p=>o766 g a1 u8 u6 p
 have u27:=f fun p=>o967 g p a1 u8 u6
 have u28:=t fun p=>o1134 g a4 p u9 u5
 have u29:=f fun p=>o532 g p u11 a2
 have u30:=f fun p=>o580 g u11 a2 p
 have u31:=f fun p=>o196 g u12 u1 p
 have u32:=f fun p=>o598 g u13 p u10
 have u33:=f fun p=>o203 g u14 u16 p
 have u34:=t fun p=>o235 g u18 a0 p
 have u35:=f fun p=>o591 g u18 p u10
 have u36:=f fun p=>o1043 g p a4 u19 u5
 have u37:=t fun p=>o735 g u4 p u20 u1
 have u38:=t fun p=>o1129 g a4 p u21 u5
 have u39:=t fun p=>o218 g u24 a2 p
 have u40:=t fun p=>o760 g a1 u8 p u31
 have u41:=t fun p=>o778 g a1 u22 p u32
 have u42:=t fun p=>o767 g a1 u8 p u33
 have u43:=f fun p=>o482 g u15 p u34
 have u44:=t fun p=>o743 g u4 u36 p u32
 have u45:=t fun p=>o58 g u37 u38 p
 have u46:=f fun p=>o558 g u40 p a0
 have u47:=t fun p=>o193 g u41 a2 p
 have u48:=t fun p=>o1392 g u25 u43 u16 p
 have u49:=f fun p=>o295 g u23 p u45
 have u50:=t fun p=>o1138 g a4 p u46 u17
 have u51:=t fun p=>o748 g u49 p a3 u6
 have u52:=f fun p=>o418 g u51 p u47
 have u53:=t fun p=>r63 g p u51 u25 u47 u26 a0 u44 a3 a4
 have u54:=f fun p=>r69 g p u53 a4 u19
 have u55:=t fun p=>o715 g u4 u54 p u29
 have u56:=t fun p=>r73 g p a0 a1 u11 u53 u54 u28 a3 a2 u52
 have u57:=f fun p=>o1110 g u55 p u20 u5
 have u58:=f fun p=>o472 g u56 p a2
 have u59:=f fun p=>o1113 g u56 p u20 u5
 have u60:=t fun p=>r74 g p u46 u50 u11 u35 u28 u58 u20 u59 u49 u57 u54 a1
 have u61:=f fun p=>r75 g p u46 u28 u55 u50 u40 u59 u27 u35 u60
 have u62:=t fun p=>o805 g u27 u59 p u61
 have u63:=t fun p=>o1349 g u3 u62 u46 p
 have u64:=f fun p=>o583 g u7 u63 p
 have u65:=t fun p=>o220 g p u64 u39
 have u66:=t fun p=>o263 g p u64 a2
 have u67:=f fun p=>o1456 g u48 p u64 u30
 have u68:=f fun p=>o463 g u55 p u65
 have u69:=f fun p=>o478 g p u42 u65
 have u70:=t fun p=>o750 g u49 p u68 u33
 have u71:=t fun p=>o727 g u4 p u69 u6
 have u72:=t fun p=>r68 g u56 u70 u46 u50 p u35 u27 u67 u66 u20
 o315 g u72 u71 u28
private lemma r77 (g:Ctx):F g 4 9 11→F g 4 6 8→F g 6 8 12→F g 0 2 3→T g 6 8 10→T g 3 9 11→F g 3 5 8→F g 1 4 9→F g 9 11 14→F g 11 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o654 g p a7 a0 a8
 have u1:=t fun p=>o808 g a7 a0 a8 p
 have u2:=t fun p=>o805 g a7 a0 p a9
 have u3:=f fun p=>o497 g a5 u2 p
 have u4:=t fun p=>o1152 g a5 u2 a6 p
 have u5:=t fun p=>o1153 g a5 u2 p a2
 have u6:=t fun p=>o288 g u3 p u1
 have u7:=f fun p=>o395 g p u5 a4
 have u8:=f fun p=>o571 g u4 p u6
 have u9:=f fun p=>o913 g u0 p a3 u7
 o802 g u9 a1 a2 u8
private lemma r78 (g:Ctx):F g 2 3 4→F g 1 2 5→T g 9 12 13→F g 11 12 14→T g 6 8 10→T g 3 9 11→F g 9 11 14→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r56 g p a5
 have u9:=f fun p=>o197 g u0 u1 p
 have u10:=t fun p=>o715 g u2 a0 p a7
 have u11:=f fun p=>o200 g u0 u3 p
 have u12:=f fun p=>o229 g u5 p u3
 have u13:=t fun p=>o764 g a1 u6 u4 p
 have u14:=f fun p=>o967 g p a1 u6 u4
 have u15:=f fun p=>o191 g u7 u3 p
 have u16:=t fun p=>o772 g a1 p u7 u1
 have u17:=t fun p=>o1134 g a5 p u7 u3
 have u18:=f fun p=>o196 g u9 u1 p
 have u19:=f fun p=>o459 g u10 p a4
 have u20:=f fun p=>o199 g u11 u3 p
 have u21:=f fun p=>o203 g u11 u12 p
 have u22:=t fun p=>o1370 g u13 u0 u1 p
 have u23:=f fun p=>o190 g u15 u3 p
 have u24:=t fun p=>o760 g a1 u6 p u18
 have u25:=f fun p=>o162 g u19 u20 p
 have u26:=t fun p=>o767 g a1 u6 p u21
 have u27:=t fun p=>o249 g u22 a2 p
 have u28:=f fun p=>o475 g p u24 a4
 have u29:=t fun p=>o176 g u26 a4 p
 have u30:=f fun p=>o559 g u24 p u27
 have u31:=t fun p=>o727 g u2 p u28 u4
 have u32:=t fun p=>o64 g u31 u16 p
 have u33:=f fun p=>o315 g p u31 u17
 have u34:=f fun p=>o388 g u31 p u29
 have u35:=f fun p=>o401 g u32 p u5
 have u36:=t fun p=>r77 g p u19 u30 u33 a4 a5 u34 u14 a6 a3
 have u37:=t fun p=>r66 g p u25 u35 a0 u14 a3 u8
 have u38:=f fun p=>o1111 g p u36 u34 u23
 have u39:=f fun p=>o1269 g u36 p u19 u30
 have u40:=f fun p=>o922 g p u33 a0 u38
 have u41:=t fun p=>o657 g u40 p u39 a3
 have u42:=t fun p=>o980 g u41 a1 u6 p
 have u43:=f fun p=>o563 g u42 u37 p
 have u44:=t fun p=>o266 g p u43 a2
 o268 g u39 u43 u44
private lemma r79 (g:Ctx):F g 3 4 5→T g 6 9 15→F g 8 10 13→T g 6 9 14→T g 7 10 13→T g 8 12 13→T g 0 1 2→F g 1 2 9→F g 4 5 6→T g 3 9 11→F g 3 5 8→T g 5 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1470 g p
 have u5:=t fun p=>r62 g p
 have u6:=t fun p=>o1125 g a9 a0 a8 p
 have u7:=t fun p=>r56 g p a9
 have u8:=f fun p=>o229 g u3 p u1
 have u9:=f fun p=>o191 g u4 u1 p
 have u10:=f fun p=>o594 g a4 p u5
 have u11:=t fun p=>o1353 g u7 u0 u1 p
 have u12:=f fun p=>o190 g u9 u1 p
 have u13:=f fun p=>o1435 g u11 p a2 u10
 have u14:=t fun p=>o1126 g a9 a0 p u12
 have u15:=f fun p=>o332 g p u14 a11
 have u16:=f fun p=>o412 g p u14 a11
 have u17:=f fun p=>o518 g u14 p a5
 have u18:=f fun p=>o928 g p u15 a8 u2
 have u19:=t fun p=>o748 g p u16 a8 u2
 have u20:=f fun p=>o1152 g a9 p a10 u17
 have u21:=f fun p=>o295 g a6 u19 p
 have u22:=t fun p=>o686 g u18 p u20 u13
 have u23:=t fun p=>o1055 g u22 u21 p u1
 have u24:=t fun p=>o1056 g u22 u21 p u8
 have u25:=f fun p=>o538 g u23 p a5
 have u26:=f fun p=>o543 g u24 a4 p
 have u27:=f fun p=>o1312 g u6 p u4 u25
 have u28:=t fun p=>o1390 g a3 u0 u25 p
 have u29:=t fun p=>o1419 g a1 u27 u13 p
 o1446 g u28 u29 a2 u26
private lemma r80 (g:Ctx):F g 1 2 5→T g 9 12 13→F g 4 5 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>r56 g p a3
 have u11:=f fun p=>r76 g p a0 a1 a2 a3
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=t fun p=>o1346 g u2 u0 u1 p
 have u14:=f fun p=>o200 g u0 u4 p
 have u15:=f fun p=>o229 g u6 p u4
 have u16:=t fun p=>o629 g p a0 u7 u5
 have u17:=t fun p=>o764 g a0 u7 u5 p
 have u18:=t fun p=>o765 g a0 u7 u5 p
 have u19:=t fun p=>o766 g a0 u7 u5 p
 have u20:=f fun p=>o963 g p a0 u7 u5
 have u21:=f fun p=>o967 g p a0 u7 u5
 have u22:=t fun p=>o1134 g a3 p u8 u4
 have u23:=f fun p=>o532 g p u10 a1
 have u24:=t fun p=>o1353 g u10 u0 u4 p
 have u25:=t fun p=>o1365 g u10 a1 p u11
 have u26:=f fun p=>o196 g u12 u1 p
 have u27:=f fun p=>o203 g u14 u15 p
 have u28:=t fun p=>o1370 g u17 u0 u1 p
 have u29:=t fun p=>o760 g a0 u7 p u26
 have u30:=t fun p=>o767 g a0 u7 p u27
 have u31:=t fun p=>o249 g u28 a1 p
 have u32:=f fun p=>o475 g p u29 u25
 have u33:=t fun p=>o176 g u30 u25 p
 have u34:=f fun p=>o559 g u29 p u31
 have u35:=t fun p=>o727 g u3 p u32 u5
 have u36:=f fun p=>o315 g p u35 u22
 have u37:=f fun p=>o384 g u35 u22 p
 have u38:=f fun p=>o388 g u35 p u33
 have u39:=f fun p=>o173 g u30 p u37
 have u40:=t fun p=>o1364 g u10 a1 u39 p
 have u41:=f fun p=>o594 g u40 p u9
 have u42:=t fun p=>r79 g p u19 u11 u18 u40 u31 u16 u20 a2 a3 u38 u33
 have u43:=f fun p=>o1431 g u13 p u11 u41
 have u44:=f fun p=>o1435 g u24 p u11 u41
 have u45:=t fun p=>r78 g p a0 a1 u44 u25 a3 u43 u23
 have u46:=f fun p=>o371 g u45 u42 p
 have u47:=f fun p=>o1254 g p u25 u46 u37
 have u48:=f fun p=>o1260 g p u46 u8 u4
 r77 g u48 u47 u34 u36 u25 a3 u38 u21 u43 u44
private lemma r81 (g:Ctx):F g 4 9 11→F g 11 12 14→F g 12 13 15→F g 0 4 9→F g 8 13 14→T g 2 3 6→T g 3 9 11→F g 6 8 12→T g 10 11 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1464 g p
 have u1:=t fun p=>o1468 g p
 have u2:=t fun p=>o702 g a3 a0 p a1
 have u3:=t fun p=>o1153 g a6 u2 p a7
 have u4:=f fun p=>o395 g a5 u3 p
 have u5:=f fun p=>o397 g a5 u3 p
 have u6:=t fun p=>o1349 g u0 u2 u4 p
 have u7:=f fun p=>o1379 g u0 p u5 a4
 have u8:=f fun p=>o583 g u1 u6 p
 have u9:=t fun p=>o705 g a3 a0 u7 p
 o1456 g a8 u9 u8 a2
private lemma r82 (g:Ctx):F g 11 12 14→T g 9 12 13→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a2
 have u9:=t fun p=>r80 g p a1 a3 a2
 have u10:=f fun p=>o200 g u0 u4 p
 have u11:=f fun p=>o229 g u5 p u4
 have u12:=f fun p=>o191 g u6 u4 p
 have u13:=t fun p=>o1134 g a2 p u6 u4
 have u14:=t fun p=>o219 g u8 a1 p
 have u15:=f fun p=>o486 g p u8 a1
 have u16:=f fun p=>o580 g u8 a1 p
 have u17:=t fun p=>o1363 g u8 a1 u0 p
 have u18:=t fun p=>o21 g u3 p u9
 have u19:=f fun p=>o199 g u10 u4 p
 have u20:=f fun p=>o203 g u10 u11 p
 have u21:=f fun p=>o190 g u12 u4 p
 have u22:=t fun p=>o1370 g u14 u0 u1 p
 have u23:=f fun p=>o591 g u17 p u7
 have u24:=t fun p=>o45 g u18 u13 p
 have u25:=f fun p=>o353 g u18 p u2
 have u26:=f fun p=>o354 g u18 u13 p
 have u27:=t fun p=>o956 g u18 u13 u3 p
 have u28:=t fun p=>o249 g u22 a1 p
 have u29:=t fun p=>o44 g u24 u13 p
 have u30:=f fun p=>o363 g u24 p u5
 have u31:=t fun p=>o1132 g a2 u25 p u19
 have u32:=t fun p=>o1133 g a2 u25 p u20
 have u33:=t fun p=>o65 g u27 u13 p
 have u34:=t fun p=>o39 g u9 u29 p
 have u35:=f fun p=>o559 g u31 p u28
 have u36:=f fun p=>o173 g u32 p u26
 have u37:=f fun p=>o298 g p u9 u33
 have u38:=f fun p=>o348 g u34 p u5
 have u39:=t fun p=>o1364 g u8 a1 u36 p
 have u40:=t fun p=>o608 g u37 u3 p u15
 have u41:=f fun p=>o1043 g p a2 u38 u4
 have u42:=f fun p=>o364 g u24 p u39
 have u43:=f fun p=>o1041 g u40 p u38 u4
 have u44:=t fun p=>o614 g u37 u3 u41 p
 have u45:=t fun p=>o615 g u37 u3 u41 p
 have u46:=f fun p=>o933 g p u37 u3 u41
 have u47:=t fun p=>o1213 g u44 u43 p a0
 have u48:=t fun p=>o1216 g u44 u42 u11 p
 have u49:=t fun p=>r81 g p a0 u16 u46 u23 u40 a2 u35 u48
 have u50:=f fun p=>o1113 g p u49 u30 u4
 have u51:=t fun p=>o1260 g u49 p u6 u4
 have u52:=t fun p=>o602 g u37 u3 p u50
 have u53:=f fun p=>o371 g u52 p u51
 have u54:=t fun p=>o1125 g a2 u53 a3 p
 have u55:=t fun p=>o1126 g a2 u53 p u21
 have u56:=f fun p=>o563 g u54 u47 p
 have u57:=f fun p=>o518 g u55 p u28
 have u58:=t fun p=>o266 g p u56 a1
 have u59:=t fun p=>o268 g p u56 u58
 have u60:=t fun p=>o1152 g a2 u59 p u57
 have u61:=f fun p=>o356 g u18 u60 p
 have u62:=f fun p=>o357 g u18 u60 p
 have u63:=t fun p=>o1314 g u54 u47 u61 p
 have u64:=f fun p=>o1334 g u54 p u62 u23
 have u65:=f fun p=>o583 g u5 u63 p
 have u66:=t fun p=>o1237 g u45 u43 u64 p
 o1456 g u48 u66 u65 u16
private lemma r83 (g:Ctx):T g 9 12 13→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r62 g p
 have u7:=t fun p=>r56 g p a1
 have u8:=t fun p=>r80 g p a0 a2 a1
 have u9:=t fun p=>r82 g p a0 a1 a2
 have u10:=f fun p=>o200 g u0 u3 p
 have u11:=f fun p=>o229 g u4 p u3
 have u12:=f fun p=>o230 g u4 p u3
 have u13:=t fun p=>o1134 g a1 p u5 u3
 have u14:=t fun p=>o219 g u7 a0 p
 have u15:=f fun p=>o486 g p u7 a0
 have u16:=t fun p=>o1353 g u7 u0 u3 p
 have u17:=t fun p=>o1363 g u7 a0 u0 p
 have u18:=t fun p=>o21 g u2 p u8
 have u19:=f fun p=>o199 g u10 u3 p
 have u20:=f fun p=>o203 g u10 u11 p
 have u21:=t fun p=>o218 g u14 a0 p
 have u22:=f fun p=>o600 g u16 u9 p
 have u23:=f fun p=>o591 g u17 p u6
 have u24:=t fun p=>o45 g u18 u13 p
 have u25:=f fun p=>o353 g u18 p u1
 have u26:=f fun p=>o354 g u18 u13 p
 have u27:=f fun p=>o355 g u18 u13 p
 have u28:=t fun p=>o956 g u18 u13 u2 p
 have u29:=t fun p=>o44 g u24 u13 p
 have u30:=t fun p=>o1132 g a1 u25 p u19
 have u31:=t fun p=>o1133 g a1 u25 p u20
 have u32:=t fun p=>o65 g u28 u13 p
 have u33:=t fun p=>o39 g u8 u29 p
 have u34:=f fun p=>o173 g u31 p u26
 have u35:=f fun p=>o298 g p u8 u32
 have u36:=f fun p=>o348 g u33 p u4
 have u37:=t fun p=>o1364 g u7 a0 u34 p
 have u38:=t fun p=>o608 g u35 u2 p u15
 have u39:=f fun p=>o1043 g p a1 u36 u3
 have u40:=f fun p=>o594 g u37 p u6
 have u41:=f fun p=>o400 g u38 p u21
 have u42:=t fun p=>o612 g u35 u2 u39 p
 have u43:=t fun p=>o615 g u35 u2 u39 p
 have u44:=f fun p=>o933 g p u35 u2 u39
 have u45:=t fun p=>o1435 g u16 u9 p u40
 have u46:=t fun p=>o1238 g u43 u41 p u22
 have u47:=f fun p=>o558 g u30 p u45
 have u48:=t fun p=>o1138 g a1 p u47 u12
 have u49:=f fun p=>o397 g u38 u48 p
 have u50:=f fun p=>o1383 g u7 p u49 u23
 have u51:=t fun p=>o706 g u44 p u50 u22
 have u52:=f fun p=>o472 g p u51 a0
 have u53:=t fun p=>o1284 g u51 a0 p u27
 have u54:=t fun p=>o602 g u35 u2 p u52
 have u55:=f fun p=>o371 g u54 p u53
 have u56:=t fun p=>o1159 g u42 u55 a2 p
 have u57:=t fun p=>r41 g a1 u45 p u55
 have u58:=t fun p=>o1336 g u56 u46 p u23
 o357 g u18 u57 u58
private lemma r84 (g:Ctx):F g 0 1 2→T g 2 3 6→F g 5 8 13→F g 12 14 15→F g 3 4 5→F g 4 5 6→F g 6 11 12→F g 8 13 14→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>o1137 g a8 p u0 u2
 have u8:=t fun p=>o629 g a0 p u5 u3
 have u9:=t fun p=>o1134 g a8 p u6 u2
 have u10:=t fun p=>o69 g a1 u7 p
 have u11:=t fun p=>o65 g u10 u9 p
 have u12:=t fun p=>o40 g u8 u11 p
 have u13:=f fun p=>o348 g u12 p u4
 have u14:=f fun p=>o1041 g a1 p u13 u2
 have u15:=f fun p=>o1043 g p a8 u13 u2
 have u16:=f fun p=>o129 g u14 a6 p
 have u17:=t fun p=>o612 g a0 u1 u15 p
 have u18:=t fun p=>o615 g a0 u1 u15 p
 have u19:=t fun p=>o1159 g u17 a4 a5 p
 have u20:=t fun p=>o1238 g u18 u16 p a3
 o1336 g u19 u20 a2 a7
private lemma r85 (g:Ctx):F g 2 7 8→T g 0 1 2→T g 3 5 8→T g 5 6 11→T g 2 3 5→F g 4 5 6→F g 9 14 15→T g 4 5 11→T g 2 3 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=t fun p=>r62 g p
 have u5:=f fun p=>o316 g p a4 a2
 have u6:=f fun p=>o388 g a4 a2 p
 have u7:=f fun p=>o1041 g a8 p a0 u1
 have u8:=f fun p=>o1043 g p a9 a0 u1
 have u9:=f fun p=>o1044 g p a7 a0 u1
 have u10:=t fun p=>o678 g u5 u8 p a6
 have u11:=t fun p=>o748 g p u9 a5 u2
 have u12:=t fun p=>o820 g u9 a5 u2 p
 have u13:=f fun p=>o295 g a1 u11 p
 have u14:=t fun p=>o1371 g u12 u0 u1 p
 have u15:=t fun p=>o1017 g a4 a2 u13 p
 have u16:=f fun p=>o601 g u14 p u4
 have u17:=f fun p=>o535 g u15 u3 p
 have u18:=t fun p=>o1214 g u10 u7 p u16
 o1323 g a3 u18 u6 u17
private lemma r86 (g:Ctx):T g 2 3 6→T g 3 5 8→F g 4 5 6→T g 11 12 14→T g 3 9 11→F g 3 4 5→F g 8 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a4
 have u9:=f fun p=>r83 g p a4 a2
 have u10:=t fun p=>o1125 g a4 a5 a2 p
 have u11:=t fun p=>o287 g p u1 a3
 have u12:=f fun p=>o148 g a2 u3 p
 have u13:=t fun p=>o782 g p a5 a2 u3
 have u14:=t fun p=>o845 g a5 a2 u3 p
 have u15:=t fun p=>o846 g a5 a2 u3 p
 have u16:=t fun p=>o61 g p u5 a0
 have u17:=f fun p=>o62 g a0 p u5
 have u18:=t fun p=>o1353 g u8 u0 u2 p
 have u19:=f fun p=>o564 g u10 p a3
 have u20:=t fun p=>o1371 g u14 u0 u2 p
 have u21:=t fun p=>o1391 g u15 u0 p a6
 have u22:=f fun p=>o388 g u16 a1 p
 have u23:=f fun p=>o390 g u16 a1 p
 have u24:=t fun p=>o1018 g u16 a1 p u6
 have u25:=f fun p=>o453 g p u18 u11
 have u26:=f fun p=>o599 g u18 u11 p
 have u27:=f fun p=>o600 g u18 a3 p
 have u28:=f fun p=>o601 g u20 p u7
 have u29:=f fun p=>o1340 g p a3 u23 a6
 have u30:=f fun p=>o276 g u9 u26 p
 have u31:=t fun p=>r84 g p a0 u23 u27 a5 a2 u19 a6 a4
 have u32:=f fun p=>o277 g u30 u27 p
 have u33:=f fun p=>o298 g u31 p u24
 have u34:=t fun p=>o853 g a5 u12 p u32
 have u35:=f fun p=>o965 g p u33 u5 u3
 have u36:=t fun p=>o796 g u35 p u9 u1
 have u37:=t fun p=>o1160 g u36 a5 p u29
 have u38:=t fun p=>r85 g p u31 a1 u10 u16 a2 u32 u37 a0 a4
 have u39:=t fun p=>o91 g u38 u4 p
 have u40:=f fun p=>o447 g u38 u4 p
 have u41:=t fun p=>o90 g u39 u4 p
 have u42:=t fun p=>o1344 g u34 u22 u40 p
 have u43:=f fun p=>o302 g u31 p u41
 have u44:=f fun p=>o551 g p u42 u7
 have u45:=t fun p=>o1090 g u38 u21 p u44
 have u46:=f fun p=>o297 g u31 p u45
 have u47:=t fun p=>o748 g u46 p a2 u3
 have u48:=t fun p=>o74 g u47 u24 p
 have u49:=f fun p=>o417 g u47 u37 p
 have u50:=f fun p=>o428 g u48 p u4
 have u51:=t fun p=>o1129 g a4 p u50 u2
 have u52:=f fun p=>o306 g p u13 u51
 have u53:=t fun p=>o641 g u52 p u17 u3
 have u54:=t fun p=>o649 g u52 u35 p u32
 have u55:=f fun p=>o970 g u53 p u43 u25
 o1211 g u54 u55 u49 u28
private lemma r87 (g:Ctx):T g 2 7 8→T g 3 9 14→T g 1 3 4→T g 3 9 11→F g 3 5 6→T g 4 5 11→F g 4 5 6→T g 0 1 2→T g 7 8 13→T g 11 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a3
 have u9:=t fun p=>o150 g a6 p a5
 have u10:=t fun p=>o93 g a0 a8 p
 have u11:=t fun p=>o287 g p u1 a9
 have u12:=t fun p=>o237 g u3 p a8
 have u13:=t fun p=>o727 g u2 p a4 u4
 have u14:=t fun p=>o91 g a0 u5 p
 have u15:=f fun p=>o447 g a0 u5 p
 have u16:=t fun p=>o87 g p u6 a0
 have u17:=t fun p=>o1134 g a3 p u6 u3
 have u18:=t fun p=>o1353 g u8 u0 u3 p
 have u19:=t fun p=>o92 g u10 a8 p
 have u20:=f fun p=>o596 g u12 p u7
 have u21:=t fun p=>o88 g p u6 u16
 have u22:=f fun p=>o384 g u13 u17 p
 have u23:=f fun p=>o453 g p u18 u11
 have u24:=t fun p=>o1435 g u18 a9 u15 p
 have u25:=f fun p=>o303 g a7 p u19
 have u26:=f fun p=>o451 g u14 p u24
 have u27:=f fun p=>o551 g p u24 u7
 have u28:=f fun p=>o1322 g u9 p u22 u26
 have u29:=t fun p=>o1090 g a0 a8 p u27
 have u30:=t fun p=>o1214 g a1 p u28 u20
 have u31:=f fun p=>o297 g a7 p u29
 have u32:=t fun p=>o748 g u31 p a6 u4
 have u33:=t fun p=>o74 g u32 u21 p
 have u34:=f fun p=>o417 g u32 a5 p
 have u35:=f fun p=>o428 g u33 p u5
 have u36:=t fun p=>o1211 g a1 p u34 u20
 have u37:=t fun p=>o1124 g u30 p u35 u3
 have u38:=f fun p=>o970 g p u36 u25 u23
 have u39:=f fun p=>o306 g p a2 u37
 o641 g u39 u38 a4 u4
private lemma r88 (g:Ctx):T g 3 5 8→F g 8 13 14→F g 4 5 6→T g 3 9 11→T g 11 12 14→F g 3 4 5→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a3
 have u9:=f fun p=>r83 g p a3 a2
 have u10:=f fun p=>o496 g a3 p a4
 have u11:=f fun p=>o97 g a5 a2 p
 have u12:=f fun p=>r86 g p a0 a2 a4 a3 a5 a1
 have u13:=t fun p=>o287 g p u1 a4
 have u14:=t fun p=>o782 g p a5 a2 u4
 have u15:=t fun p=>o845 g a5 a2 u4 p
 have u16:=t fun p=>o846 g a5 a2 u4 p
 have u17:=f fun p=>o1104 g p a5 a2 u4
 have u18:=t fun p=>o117 g p u6 a0
 have u19:=t fun p=>o1353 g u8 u0 u3 p
 have u20:=f fun p=>o265 g u10 u9 p
 have u21:=f fun p=>o95 g u11 a2 p
 have u22:=t fun p=>o1371 g u15 u0 u3 p
 have u23:=t fun p=>o1391 g u16 u0 p a1
 have u24:=f fun p=>o71 g u12 u17 p
 have u25:=t fun p=>o608 g p u2 u12 u17
 have u26:=f fun p=>o599 g u19 u13 p
 have u27:=f fun p=>o600 g u19 a4 p
 have u28:=t fun p=>o727 g u2 p u21 u4
 have u29:=f fun p=>o601 g u22 p u7
 have u30:=t fun p=>o741 g u2 u24 p u9
 have u31:=f fun p=>o276 g u9 u26 p
 have u32:=f fun p=>o315 g p u28 u18
 have u33:=f fun p=>o388 g u28 a0 p
 have u34:=f fun p=>o390 g u28 a0 p
 have u35:=t fun p=>o1018 g u28 a0 p u6
 have u36:=f fun p=>o277 g u31 u27 p
 have u37:=f fun p=>o923 g p u32 u12 u17
 have u38:=f fun p=>o1340 g p a4 u34 a1
 have u39:=f fun p=>o298 g u25 p u35
 have u40:=t fun p=>o678 g u32 u24 p u36
 have u41:=t fun p=>o659 g u37 p u20 u29
 have u42:=t fun p=>o661 g u37 p u9 u1
 have u43:=t fun p=>o1160 g u30 a5 p u38
 have u44:=t fun p=>o1205 g u40 a5 a2 p
 have u45:=t fun p=>o995 g u42 u39 p u38
 have u46:=f fun p=>r87 g p u40 u14 a3 u21 u43 a2 u25 u23 a4
 have u47:=t fun p=>o983 g u41 p u46 u3
 have u48:=f fun p=>o1039 g u28 p u46 u3
 have u49:=f fun p=>o1044 g p u43 u46 u3
 have u50:=f fun p=>o301 g u25 u47 p
 have u51:=t fun p=>o1211 g u40 u48 p u29
 have u52:=t fun p=>o748 g p u49 a2 u4
 have u53:=t fun p=>o1087 g u45 u51 u50 p
 have u54:=f fun p=>o295 g u25 u52 p
 have u55:=f fun p=>o594 g u53 p u7
 have u56:=t fun p=>o1017 g u28 a0 u54 p
 have u57:=t fun p=>o1342 g u44 u33 p u55
 o535 g u56 u5 u57
private lemma r89 (g:Ctx):F g 3 5 8→F g 3 4 5→T g 11 12 14→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>o101 g a1 a0 p
 have u10:=f fun p=>o496 g a3 p a2
 have u11:=f fun p=>r41 g a3 p a0 a1
 have u12:=t fun p=>r56 g p a3
 have u13:=f fun p=>o97 g a1 a4 p
 have u14:=t fun p=>o1125 g a3 a1 a4 p
 have u15:=f fun p=>r83 g p a3 a4
 have u16:=t fun p=>o287 g p u2 a2
 have u17:=t fun p=>o845 g a1 a4 u5 p
 have u18:=f fun p=>o1104 g p a1 a4 u5
 have u19:=f fun p=>o230 g u6 p u4
 have u20:=f fun p=>o116 g a0 u7 p
 have u21:=f fun p=>o191 g u7 u4 p
 have u22:=t fun p=>o1134 g a3 p u7 u4
 have u23:=t fun p=>o1353 g u12 u0 u4 p
 have u24:=f fun p=>o95 g u13 a4 p
 have u25:=f fun p=>o265 g u10 u15 p
 have u26:=t fun p=>o1371 g u17 u0 u4 p
 have u27:=t fun p=>o1131 g a3 u9 p u19
 have u28:=t fun p=>o1135 g a3 a0 p u19
 have u29:=t fun p=>o735 g u3 p u20 u1
 have u30:=f fun p=>o190 g u21 u4 p
 have u31:=f fun p=>o548 g p u23 u16
 have u32:=f fun p=>o599 g u23 u16 p
 have u33:=f fun p=>o600 g u23 a2 p
 have u34:=t fun p=>o1435 g u23 a2 u11 p
 have u35:=t fun p=>o727 g u3 p u24 u5
 have u36:=f fun p=>o601 g u26 p u8
 have u37:=t fun p=>o65 g u29 u22 p
 have u38:=f fun p=>o119 g a0 u30 p
 have u39:=t fun p=>o1126 g a3 a1 p u30
 have u40:=f fun p=>o276 g u15 u32 p
 have u41:=f fun p=>o551 g p u34 u8
 have u42:=f fun p=>o594 g p u34 u8
 have u43:=f fun p=>o315 g p u35 u22
 have u44:=f fun p=>o384 g u35 u22 p
 have u45:=f fun p=>o332 g p u39 u28
 have u46:=f fun p=>o367 g p u39 u28
 have u47:=f fun p=>o412 g p u39 u28
 have u48:=f fun p=>o277 g u40 u33 p
 have u49:=f fun p=>o1322 g u14 p u44 u42
 have u50:=f fun p=>o1332 g p u16 u44 u42
 have u51:=f fun p=>o926 g p u45 a4 u5
 have u52:=t fun p=>o651 g p u46 a4 u5
 have u53:=t fun p=>o682 g p u47 a4 u5
 have u54:=t fun p=>o748 g p u47 a4 u5
 have u55:=f fun p=>o1022 g p u47 a4 u5
 have u56:=t fun p=>o659 g u51 p u25 u36
 have u57:=t fun p=>o661 g u51 p u15 u2
 have u58:=f fun p=>o311 g u52 p u27
 have u59:=f fun p=>o323 g u53 p u27
 have u60:=t fun p=>o678 g u43 u55 p u48
 have u61:=t fun p=>o984 g u56 p a0 u30
 have u62:=t fun p=>o998 g u57 u46 a4 p
 have u63:=t fun p=>o1211 g u60 u38 p u36
 have u64:=t fun p=>o1214 g u60 p u49 u36
 have u65:=f fun p=>o307 g p u61 u22
 have u66:=f fun p=>o1326 g u62 p u44 u42
 have u67:=f fun p=>o972 g p u64 u58 u31
 have u68:=f fun p=>o1040 g p u64 u59 u31
 have u69:=f fun p=>o3 g u65 u67 p
 have u70:=t fun p=>o608 g p u3 u68 u18
 have u71:=t fun p=>o656 g u69 p u66 u2
 have u72:=f fun p=>o297 g u70 u54 p
 have u73:=f fun p=>o298 g u70 p u37
 have u74:=f fun p=>o1086 g p u63 u72 u41
 o992 g u71 u73 u74 u50
private lemma r90 (g:Ctx):F g 2 4 8→T g 3 6 14→F g 11 13 14→F g 4 8 13→T g 2 5 11→T g 2 3 5→F g 4 8 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1085 g a4 p a0 a3
 have u1:=f fun p=>o1038 g a5 p a0 a6
 o1204 g a1 u1 u0 a2
private lemma r91 (g:Ctx):F g 2 3 6→T g 0 1 2→T g 1 3 4→F g 2 8 11→T g 3 9 11→F g 3 5 6→T g 4 5 11→F g 4 5 6→F g 4 8 13→F g 4 8 11→F g 5 11 12→F g 9 14 15→F g 6 14 15→F g 3 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _a11 a12 a13=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=f fun p=>o351 g a2 p a6
 have u9:=t fun p=>o149 g a7 p a6
 have u10:=f fun p=>r83 g p a4 a7
 have u11:=t fun p=>o730 g u2 a0 a13 p
 have u12:=t fun p=>o734 g u2 a0 p a12
 have u13:=t fun p=>o727 g u2 p a5 u4
 have u14:=f fun p=>o230 g u5 p u3
 have u15:=t fun p=>o1134 g a4 p u6 u3
 have u16:=t fun p=>o848 g u8 a7 p a12
 have u17:=t fun p=>o1371 g u11 u0 u3 p
 have u18:=t fun p=>o66 g u13 u15 p
 have u19:=f fun p=>o315 g p u13 u15
 have u20:=t fun p=>o1343 g u16 a10 p u1
 have u21:=f fun p=>o601 g u17 p u7
 have u22:=t fun p=>o65 g u18 u15 p
 have u23:=f fun p=>o923 g p u19 a0 a13
 have u24:=f fun p=>o534 g u9 p u20
 have u25:=f fun p=>o298 g a1 p u22
 have u26:=t fun p=>o661 g u23 p u10 u1
 have u27:=t fun p=>o671 g u19 a0 p u24
 have u28:=t fun p=>o995 g u26 u25 p a10
 have u29:=t fun p=>r90 g p u12 u21 a8 u28 u13 a9
 have u30:=f fun p=>o296 g a1 p u29
 have u31:=t fun p=>o748 g u30 p a7 u4
 have u32:=t fun p=>o74 g u31 u22 p
 have u33:=f fun p=>o417 g u31 a6 p
 have u34:=t fun p=>o1045 g u31 a6 p u14
 have u35:=f fun p=>o428 g u32 p u5
 have u36:=t fun p=>o1204 g u12 p u33 u21
 have u37:=f fun p=>o302 g a1 p u34
 have u38:=t fun p=>o1124 g u27 p u35 u3
 have u39:=f fun p=>o970 g p u36 u37 a3
 have u40:=f fun p=>o306 g p a2 u38
 o641 g u40 u39 a5 u4
private lemma r92 (g:Ctx):T g 3 5 11→T g 0 1 2→F g 4 5 6→T g 1 3 4→T g 2 5 7→F g 3 5 6→F g 4 8 11→F g 2 8 11→F g 1 2 8→False:=
 fun a0 _a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o970 g p a0 a8 a7
 have u5:=t fun p=>o727 g u0 p a5 u2
 have u6:=t fun p=>o641 g p u4 a5 u2
 have u7:=t fun p=>o1038 g u5 a0 p a6
 have u8:=f fun p=>o306 g u6 a3 p
 have u9:=f fun p=>o37 g p u7 a8
 have u10:=t fun p=>o1123 g a0 u8 p u1
 have u11:=t fun p=>o748 g u9 p a2 u2
 have u12:=f fun p=>o428 g p u10 u3
 o74 g u11 a4 u12
private lemma r93 (g:Ctx):T g 0 1 2→F g 5 11 12→F g 4 8 11→F g 4 5 6→F g 2 8 11→T g 3 5 8→T g 3 9 11→F g 4 8 13→F g 12 14 15→F g 12 13 15→F g 7 8 13→F g 3 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r83 g p a6 a3
 have u10:=f fun p=>o97 g a11 a3 p
 have u11:=t fun p=>o1125 g a6 a11 a3 p
 have u12:=t fun p=>o782 g p a11 a3 u4
 have u13:=t fun p=>o845 g a11 a3 u4 p
 have u14:=f fun p=>o1104 g p a11 a3 u4
 have u15:=t fun p=>o117 g p u7 a5
 have u16:=f fun p=>o276 g u9 a9 p
 have u17:=f fun p=>o95 g u10 a3 p
 have u18:=t fun p=>o1371 g u13 u0 u3 p
 have u19:=f fun p=>o277 g u16 a8 p
 have u20:=t fun p=>o727 g u2 p u17 u4
 have u21:=f fun p=>o601 g u18 p u8
 have u22:=t fun p=>o1018 g u20 a5 p u7
 have u23:=f fun p=>o298 g a0 p u22
 have u24:=f fun p=>o965 g p u23 u6 u4
 have u25:=t fun p=>o796 g u24 p u9 u1
 have u26:=t fun p=>o1159 g u25 a11 a3 p
 have u27:=t fun p=>o1160 g u25 a11 p a1
 have u28:=f fun p=>o1325 g u26 p u7 a10
 have u29:=f fun p=>o227 g u28 a9 p
 have u30:=f fun p=>o228 g u29 a8 p
 have u31:=t fun p=>r91 g p a0 u12 a4 a6 u17 u27 a3 a7 a2 a1 u19 u30 u14
 have u32:=t fun p=>r85 g p a0 a5 u11 u20 a3 u19 u27 u31 a6
 have u33:=t fun p=>o91 g u32 u5 p
 have u34:=f fun p=>o326 g p u32 u5
 have u35:=t fun p=>o90 g u33 u5 p
 have u36:=f fun p=>o12 g p u22 u34
 have u37:=f fun p=>o302 g a0 p u35
 have u38:=f fun p=>o925 g p u36 u6 u4
 have u39:=f fun p=>r92 g p a0 a3 u12 u22 u17 a2 a4 u37
 have u40:=t fun p=>o661 g u38 p u9 u1
 have u41:=t fun p=>o995 g u40 u23 p a1
 have u42:=t fun p=>o997 g u40 p u39 a1
 have u43:=f fun p=>o307 g p u42 u15
 have u44:=t fun p=>o649 g u43 u24 p u19
 have u45:=t fun p=>o1211 g u44 u39 p u21
 have u46:=f fun p=>o417 g p u27 u45
 have u47:=t fun p=>o1085 g u41 u45 p a7
 have u48:=t fun p=>o748 g p u46 a3 u4
 o37 g u48 u47 u37
private lemma r94 (g:Ctx):F g 3 4 5→T g 11 12 14→F g 4 5 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>o97 g a0 a2 p
 have u10:=t fun p=>o1125 g a3 a0 a2 p
 have u11:=t fun p=>r56 g p a3
 have u12:=t fun p=>r89 g p a0 a1 a3 a2
 have u13:=t fun p=>o287 g p u1 a1
 have u14:=t fun p=>o845 g a0 a2 u4 p
 have u15:=f fun p=>o1104 g p a0 a2 u4
 have u16:=f fun p=>o95 g u9 a2 p
 have u17:=t fun p=>o1353 g u11 u0 u3 p
 have u18:=t fun p=>r88 g u12 p a2 a3 a1 a0
 have u19:=t fun p=>o1371 g u14 u0 u3 p
 have u20:=t fun p=>o727 g u2 p u16 u4
 have u21:=f fun p=>o453 g p u17 u13
 have u22:=f fun p=>o548 g p u17 u13
 have u23:=f fun p=>o599 g u17 u13 p
 have u24:=f fun p=>o600 g u17 a1 p
 have u25:=f fun p=>o549 g p u18 u8
 have u26:=f fun p=>o591 g p u18 u8
 have u27:=f fun p=>o601 g u19 p u8
 have u28:=t fun p=>o1018 g u20 u12 p u7
 have u29:=f fun p=>o1321 g u10 p u7 u26
 have u30:=f fun p=>o1331 g p u13 u7 u26
 have u31:=f fun p=>r93 g p u30 u22 a2 u21 u12 a3 u25 u24 u23 u26 a0
 have u32:=t fun p=>o608 g u31 u2 p u15
 have u33:=t fun p=>o629 g u31 p u6 u4
 have u34:=t fun p=>o40 g u33 u28 p
 have u35:=f fun p=>o348 g u34 p u5
 have u36:=f fun p=>o1041 g u32 p u35 u3
 have u37:=f fun p=>o1043 g p a3 u35 u3
 have u38:=f fun p=>o1214 g p u36 u29 u27
 o614 g u31 u2 u37 u38
private lemma r95 (g:Ctx):F g 0 1 2→F g 9 11 13→F g 11 13 14→T g 3 9 11→T g 3 4 5→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>o629 g a0 p u4 u2
 have u7:=t fun p=>o1134 g a3 p u5 u1
 have u8:=t fun p=>o21 g u0 p u6
 have u9:=t fun p=>o45 g u8 u7 p
 have u10:=t fun p=>o44 g u9 u7 p
 have u11:=f fun p=>o363 g u9 p u3
 have u12:=t fun p=>o39 g u6 u10 p
 have u13:=f fun p=>o348 g u12 p u3
 have u14:=f fun p=>o1043 g p a3 u13 u1
 have u15:=f fun p=>r69 g p a4 a3 u13
 have u16:=f fun p=>o933 g p a0 u0 u14
 have u17:=t fun p=>o602 g a0 u0 u15 p
 have u18:=t fun p=>o704 g u16 p a1 a2
 o1113 g u17 u18 u11 u1
private lemma r96 (g:Ctx):T g 2 3 5→F g 1 2 5→T g 3 4 5→T g 6 9 12→T g 11 12 14→F g 4 6 9→F g 9 12 13→T g 3 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>o66 g a0 a7 p
 have u9:=f fun p=>o315 g p a0 a7
 have u10:=f fun p=>o384 g a0 a7 p
 have u11:=f fun p=>o385 g a0 a7 p
 have u12:=t fun p=>o287 g p u1 a4
 have u13:=f fun p=>o1450 g p a4 a6 u1
 have u14:=t fun p=>o1353 g a3 u0 u2 p
 have u15:=f fun p=>o230 g u4 p u2
 have u16:=f fun p=>o86 g u5 u3 p
 have u17:=f fun p=>o967 g p a1 u5 u3
 have u18:=f fun p=>o401 g u8 p u4
 have u19:=f fun p=>o190 g u11 u2 p
 have u20:=f fun p=>o267 g p u12 a6
 have u21:=t fun p=>o259 g u14 u12 p
 have u22:=f fun p=>o599 g u14 u12 p
 have u23:=f fun p=>o600 g u14 a4 p
 have u24:=t fun p=>o1434 g u14 a4 u15 p
 have u25:=t fun p=>o776 g a1 u16 p a6
 have u26:=t fun p=>o809 g u17 p a6 u1
 have u27:=f fun p=>o1108 g a2 p u18 u2
 have u28:=f fun p=>o601 g u21 p u7
 have u29:=f fun p=>o276 g a6 u22 p
 have u30:=t fun p=>o170 g p u13 u26
 have u31:=f fun p=>o277 g u29 u23 p
 have u32:=f fun p=>o1113 g p u30 u18 u2
 have u33:=t fun p=>o1260 g u30 p u6 u2
 have u34:=f fun p=>o327 g p a2 u33
 have u35:=f fun p=>o371 g p a2 u33
 have u36:=t fun p=>o693 g u34 u32 p u31
 have u37:=t fun p=>o665 g u9 u35 p a5
 have u38:=f fun p=>o922 g p u9 u35 u32
 have u39:=t fun p=>o1299 g u36 u27 p u28
 have u40:=f fun p=>o1110 g u37 p u18 u2
 have u41:=t fun p=>o659 g u38 p u20 u28
 have u42:=f fun p=>o393 g a0 p u39
 have u43:=t fun p=>o1301 g u36 u40 p u28
 have u44:=t fun p=>o980 g u41 a1 u5 p
 have u45:=t fun p=>o981 g u41 a1 p u19
 have u46:=t fun p=>o223 g u43 u12 p
 have u47:=t fun p=>o1321 g u44 u43 u6 p
 have u48:=t fun p=>o1322 g u44 u43 u10 p
 have u49:=f fun p=>o591 g u47 p u7
 have u50:=f fun p=>o594 g u48 p u7
 have u51:=f fun p=>r67 g p u25 u24 u22 u44 a3 u49 a1 u9 u42 u46 a5 u18 a2
 have u52:=t fun p=>o1435 g u14 a4 p u50
 have u53:=t fun p=>o1261 g u30 u51 p u15
 o439 g u45 u53 u52
private lemma r97 (g:Ctx):T g 0 1 9→T g 4 6 11→T g 2 5 7→F g 0 2 4→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1466 g p
 have u1:=f fun p=>o1467 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o1469 g p
 have u4:=t fun p=>o924 g a0 a3 p a4
 have u5:=t fun p=>o925 g a0 p u3 u1
 have u6:=t fun p=>o1046 g u4 a1 p u0
 have u7:=t fun p=>o12 g u5 a2 p
 o326 g u7 u6 u2
private lemma r98 (g:Ctx):T g 7 8 13→T g 2 5 7→F g 4 7 8→F g 9 12 13→F g 3 8 11→F g 0 2 4→F g 4 5 6→T g 4 6 7→T g 4 5 7→T g 8 12 13→T g 3 5 6→T g 4 9 12→F g 6 8 13→T g 11 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 _a9 a10 _a11 a12 a13=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>o353 g p a10 u0
 have u10:=t fun p=>o287 g p u1 a13
 have u11:=t fun p=>o237 g u4 p a0
 have u12:=f fun p=>o1259 g p u2 a2 u4
 have u13:=f fun p=>o230 g u6 p u4
 have u14:=f fun p=>o591 g a0 p u8
 have u15:=f fun p=>o21 g u3 u9 p
 have u16:=f fun p=>o267 g p u10 a3
 have u17:=f fun p=>o596 g u11 p u8
 have u18:=f fun p=>o1386 g p a13 a12 u14
 have u19:=t fun p=>o768 g u15 u7 p u18
 have u20:=f fun p=>o480 g a10 u19 p
 have u21:=t fun p=>o1115 g a10 u19 p u4
 have u22:=t fun p=>o1116 g a10 u19 p u13
 have u23:=f fun p=>o401 g p u21 u6
 have u24:=f fun p=>o958 g p a8 u3 u23
 have u25:=f fun p=>o960 g p a7 u3 u23
 have u26:=t fun p=>o651 g p u24 a6 u5
 have u27:=t fun p=>o803 g u25 p u20 u17
 have u28:=f fun p=>r97 g p u27 a1 a5 u12
 have u29:=t fun p=>o659 g u28 p u16 u17
 have u30:=t fun p=>o978 g u29 u3 p a4
 have u31:=t fun p=>o987 g u29 p a2 u4
 have u32:=f fun p=>o319 g p u30 u22
 o917 g u26 u31 u32 u23
private lemma r99 (g:Ctx):T g 2 5 7→T g 11 12 14→F g 4 5 6→F g 9 12 13→T g 3 4 5→T g 6 9 12→T g 3 5 7→T g 0 1 2→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>o98 g a4 a6 p
 have u11:=f fun p=>o298 g a7 p a0
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=t fun p=>o287 g p u2 a1
 have u14:=f fun p=>o1450 g p a1 a3 u2
 have u15:=t fun p=>o1353 g a5 u0 u4 p
 have u16:=f fun p=>o148 g a2 u5 p
 have u17:=f fun p=>o230 g u6 p u4
 have u18:=f fun p=>o466 g u10 p u6
 have u19:=f fun p=>o967 g p u11 u7 u5
 have u20:=f fun p=>o196 g u12 u1 p
 have u21:=f fun p=>o267 g p u13 a3
 have u22:=t fun p=>o259 g u15 u13 p
 have u23:=f fun p=>o494 g p u15 u13
 have u24:=t fun p=>o1436 g u15 a1 p u2
 have u25:=f fun p=>o147 g u16 u5 p
 have u26:=t fun p=>o809 g u19 p a3 u2
 have u27:=t fun p=>o760 g u11 u7 p u20
 have u28:=f fun p=>o601 g u22 p u9
 have u29:=f fun p=>r96 g p u11 a4 a5 a1 u25 a3 a6
 have u30:=t fun p=>o170 g p u14 u26
 have u31:=f fun p=>o53 g p a4 u29
 have u32:=t fun p=>o727 g u3 u29 p u5
 have u33:=t fun p=>o1260 g u30 p u8 u4
 have u34:=t fun p=>o1262 g u30 p u0 u4
 have u35:=f fun p=>o20 g u3 u31 p
 have u36:=f fun p=>o476 g u32 u27 p
 have u37:=t fun p=>o748 g u35 p a2 u5
 have u38:=f fun p=>o320 g p u37 u33
 have u39:=f fun p=>r98 g p a0 u18 a3 u23 u38 a2 u34 u33 u24 u32 u26 u36 a1
 have u40:=f fun p=>o1366 g p u13 u0 u39
 have u41:=t fun p=>o768 g u11 u7 p u40
 have u42:=f fun p=>o480 g u32 u41 p
 have u43:=t fun p=>o1115 g u32 u41 p u4
 have u44:=t fun p=>o1116 g u32 u41 p u17
 have u45:=f fun p=>o401 g p u43 u6
 have u46:=f fun p=>o958 g p u33 u3 u45
 have u47:=f fun p=>o960 g p u34 u3 u45
 have u48:=t fun p=>o651 g p u46 a2 u5
 have u49:=t fun p=>o803 g u47 p u42 u28
 have u50:=f fun p=>r97 g p u49 a0 u38 u25
 have u51:=t fun p=>o659 g u50 p u21 u28
 have u52:=t fun p=>o978 g u51 u3 p u23
 have u53:=t fun p=>o987 g u51 p u18 u4
 have u54:=f fun p=>o319 g p u52 u44
 o917 g u48 u53 u54 u45
private lemma r100 (g:Ctx):T g 11 12 14→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r62 g p
 have u7:=f fun p=>o496 g a1 p a0
 have u8:=t fun p=>r56 g p a1
 have u9:=f fun p=>r83 g p a1 a2
 have u10:=t fun p=>r94 g p a0 a2 a1
 have u11:=t fun p=>o287 g p u2 a0
 have u12:=t fun p=>o1134 g a1 p u5 u4
 have u13:=t fun p=>o1353 g u8 u0 u4 p
 have u14:=f fun p=>o265 g u7 u9 p
 have u15:=t fun p=>o259 g u13 u11 p
 have u16:=f fun p=>o601 g u15 p u6
 have u17:=t fun p=>r95 g p u14 u16 a1 u10
 have u18:=f fun p=>r99 g p a0 a2 u9 u10 u8 u12 u17
 have u19:=f fun p=>o65 g p u12 u18
 have u20:=t fun p=>o772 g p u18 u5 u1
 have u21:=f fun p=>o956 g p u12 u3 u19
 o21 g u3 u21 u20
private lemma r101 (g:Ctx):F g 2 5 7→T g 3 5 7→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1470 g p
 have u3:=f fun p=>o65 g p a1 a0
 have u4:=t fun p=>o772 g p a0 u2 u0
 have u5:=f fun p=>o956 g p a1 u1 u3
 o21 g u1 u5 u4
private lemma r102 (g:Ctx):T g 3 6 8→F g 8 13 14→F g 3 6 11→T g 3 9 15→T g 5 6 11→T g 6 11 12→T g 2 3 5→T g 3 9 11→F g 3 4 5→F g 10 13 14→T g 6 9 14→T g 2 3 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1466 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o1470 g p
 have u4:=f fun p=>o395 g a11 a0 p
 have u5:=f fun p=>o396 g a11 a0 p
 have u6:=f fun p=>o230 g u2 p u1
 have u7:=t fun p=>o1312 g a4 a5 u3 p
 have u8:=t fun p=>o1397 g a10 u4 p a9
 have u9:=t fun p=>o1398 g a10 u5 p u0
 have u10:=t fun p=>o1396 g a10 u4 u6 p
 have u11:=t fun p=>r41 g a7 u8 p a8
 have u12:=f fun p=>o589 g u7 u9 p
 have u13:=f fun p=>o388 g a6 u11 p
 have u14:=f fun p=>o390 g a6 u11 p
 have u15:=t fun p=>o1314 g a4 a5 u13 p
 have u16:=f fun p=>o1334 g a4 p u14 a1
 have u17:=f fun p=>o583 g u2 u15 p
 have u18:=t fun p=>o1237 g a3 a2 u16 p
 o1456 g u10 u18 u17 u12
private lemma r103 (g:Ctx):T g 8 12 13→F g 11 12 13→F g 0 1 2→F g 2 5 8→T g 3 11 12→T g 3 9 11→F g 3 6 8→T g 4 5 8→T g 5 6 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o518 g a7 p a0
 have u3:=f fun p=>o111 g p a8 a6
 have u4:=f fun p=>o1063 g p a4 a3 u2
 have u5:=f fun p=>o1152 g a5 p u3 u2
 have u6:=f fun p=>o940 g p a2 u1 u4
 o709 g u6 u5 a1 u0
private lemma r104 (g:Ctx):F g 3 4 5→T g 1 2 5→T g 3 9 11→T g 2 3 5→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>o22 g a1 a3 p
 have u11:=f fun p=>o97 g a0 a4 p
 have u12:=t fun p=>o1125 g a2 a0 a4 p
 have u13:=f fun p=>r94 g a0 p a4 a2
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=f fun p=>o383 g a3 p u2
 have u16:=f fun p=>o200 g u0 u5 p
 have u17:=t fun p=>o846 g a0 a4 u6 p
 have u18:=f fun p=>o1104 g p a0 a4 u6
 have u19:=f fun p=>o1105 g p a0 a4 u6
 have u20:=f fun p=>o229 g u7 p u5
 have u21:=f fun p=>o230 g u7 p u5
 have u22:=f fun p=>o191 g u8 u5 p
 have u23:=t fun p=>o1134 g a2 p u8 u5
 have u24:=f fun p=>o286 g u13 u3 p
 have u25:=f fun p=>o196 g u14 u1 p
 have u26:=f fun p=>o199 g u16 u5 p
 have u27:=t fun p=>o1388 g u17 u0 u1 p
 have u28:=t fun p=>o1389 g u17 u0 u5 p
 have u29:=f fun p=>o190 g u22 u5 p
 have u30:=f fun p=>o192 g u22 u20 p
 have u31:=f fun p=>o354 g u10 u23 p
 have u32:=t fun p=>r101 g p u23
 have u33:=t fun p=>o842 g a0 a4 p u25
 have u34:=t fun p=>o1128 g a2 u11 p u26
 have u35:=t fun p=>o1126 g a2 a0 p u29
 have u36:=t fun p=>o1127 g a2 a0 p u30
 have u37:=t fun p=>o40 g a1 u32 p
 have u38:=f fun p=>o298 g p a1 u32
 have u39:=f fun p=>o348 g u37 p u7
 have u40:=t fun p=>o608 g u38 u4 p u18
 have u41:=t fun p=>o610 g u38 u4 p u19
 have u42:=f fun p=>o1043 g p a2 u39 u5
 have u43:=f fun p=>o1041 g u40 p u39 u5
 have u44:=t fun p=>o614 g u38 u4 u42 p
 have u45:=t fun p=>o615 g u38 u4 u42 p
 have u46:=t fun p=>o1213 g u44 u43 p u13
 have u47:=t fun p=>o1214 g u44 u43 p u24
 have u48:=f fun p=>o563 g u12 u46 p
 have u49:=t fun p=>o1313 g u12 u46 u31 p
 have u50:=t fun p=>o1321 g u12 u47 u8 p
 have u51:=t fun p=>o1322 g u12 u47 u31 p
 have u52:=t fun p=>o1218 g u44 p u48 u3
 have u53:=f fun p=>o591 g u50 p u9
 have u54:=f fun p=>o594 g u51 p u9
 have u55:=f fun p=>r102 g p u53 u43 u45 u12 u46 a3 a2 a0 u54 u17 u40
 have u56:=f fun p=>o110 g u15 u55 p
 have u57:=t fun p=>o1138 g a2 u55 p u21
 have u58:=t fun p=>o1135 g a2 u56 p u21
 have u59:=f fun p=>o524 g u34 u57 p
 have u60:=f fun p=>o342 g a1 p u58
 have u61:=t fun p=>o1438 g u27 u59 p u3
 have u62:=f fun p=>r103 g p u48 u38 u60 u52 a2 u55 u35 u33
 have u63:=f fun p=>o520 g u36 p u61
 have u64:=f fun p=>o592 g u49 u61 p
 have u65:=t fun p=>o1217 g u44 p u62 u3
 have u66:=f fun p=>o1445 g u28 p u62 u64
 have u67:=t fun p=>o1059 g u41 u65 p u63
 have u68:=t fun p=>o1237 g u45 u43 p u66
 have u69:=f fun p=>o343 g a1 u67 p
 o1335 g u12 u68 u69 u54
private lemma r105 (g:Ctx):F g 8 12 13→T g 8 11 14→T g 5 6 8→T g 7 10 12→T g 3 9 11→T g 2 3 6→F g 0 4 9→F g 4 9 11→T g 9 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=t fun p=>o106 g p a7 a4
 have u7:=t fun p=>o1346 g u3 u0 u1 p
 have u8:=t fun p=>o1361 g u3 a8 p a0
 have u9:=f fun p=>o230 g u5 p u4
 have u10:=f fun p=>o1432 g u7 p a0 u2
 have u11:=f fun p=>o396 g a5 p u8
 have u12:=t fun p=>o705 g a6 a7 u10 p
 have u13:=t fun p=>o1122 g u6 u11 p u9
 have u14:=t fun p=>o1445 g a1 u12 a0 p
 have u15:=f fun p=>o557 g a2 u13 p
 have u16:=f fun p=>o592 g a3 p u14
 o1428 g u7 a8 u15 u16
private lemma r106 (g:Ctx):T g 1 2 5→T g 2 3 5→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>o22 g a0 a1 p
 have u12:=f fun p=>r83 g p a2 a3
 have u13:=f fun p=>r100 g p a2 a3
 have u14:=t fun p=>r104 g p a0 a2 a1 a3
 have u15:=f fun p=>o383 g a1 p u1
 have u16:=f fun p=>o200 g u0 u5 p
 have u17:=f fun p=>o229 g u7 p u5
 have u18:=f fun p=>o1021 g a1 p u8 u6
 have u19:=t fun p=>o1134 g a2 p u9 u5
 have u20:=f fun p=>o286 g u13 u2 p
 have u21:=f fun p=>o199 g u16 u5 p
 have u22:=f fun p=>o203 g u16 u17 p
 have u23:=f fun p=>o112 g u18 u6 p
 have u24:=t fun p=>o45 g u11 u19 p
 have u25:=f fun p=>o354 g u11 u19 p
 have u26:=t fun p=>r101 g p u19
 have u27:=t fun p=>o1132 g a2 u15 p u21
 have u28:=t fun p=>o1133 g a2 u15 p u22
 have u29:=f fun p=>o363 g u24 p u7
 have u30:=t fun p=>o40 g a0 u26 p
 have u31:=f fun p=>o298 g p a0 u26
 have u32:=f fun p=>o173 g u28 p u25
 have u33:=f fun p=>o348 g u30 p u7
 have u34:=t fun p=>o608 g u31 u4 p u23
 have u35:=t fun p=>r95 g u31 p u20 a2 u14
 have u36:=f fun p=>o1043 g p a2 u33 u5
 have u37:=f fun p=>r69 g p u14 a2 u33
 have u38:=t fun p=>o265 g p u12 u35
 have u39:=t fun p=>o1180 g a2 u35 u29 p
 have u40:=t fun p=>o1358 g u3 u35 u32 p
 have u41:=t fun p=>o614 g u31 u4 u36 p
 have u42:=f fun p=>o933 g p u31 u4 u36
 have u43:=t fun p=>o602 g u31 u4 u37 p
 have u44:=t fun p=>o606 g u31 u4 u37 p
 have u45:=t fun p=>o1154 g a2 u38 u29 p
 have u46:=t fun p=>o1348 g u3 u38 u32 p
 have u47:=f fun p=>o591 g u39 p u10
 have u48:=f fun p=>o364 g u24 p u40
 have u49:=t fun p=>o1215 g u41 u29 u5 p
 have u50:=f fun p=>o471 g u43 p u38
 have u51:=t fun p=>o1200 g u44 u48 u17 p
 have u52:=t fun p=>r105 g p u49 u27 u46 a2 u34 u42 u50 u35
 have u53:=f fun p=>o559 g u27 p u52
 have u54:=f fun p=>o589 g u45 u52 p
 r81 g u50 u13 u54 u42 u47 u34 a2 u53 u51
private lemma r107 (g:Ctx):T g 2 3 6→F g 4 6 11→T g 9 11 12→T g 2 3 5→T g 8 12 13→F g 8 13 14→F g 1 2 5→T g 3 9 11→F g 0 1 9→F g 2 3 4→F g 11 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=f fun p=>o383 g a3 p u2
 have u13:=t fun p=>o1347 g u4 a2 u0 p
 have u14:=t fun p=>o1137 g a7 p u0 u6
 have u15:=f fun p=>o229 g u8 p u6
 have u16:=f fun p=>o230 g u8 p u6
 have u17:=t fun p=>o765 g a6 u9 u7 p
 have u18:=f fun p=>o967 g p a6 u9 u7
 have u19:=f fun p=>o191 g u10 u6 p
 have u20:=f fun p=>o196 g u11 u1 p
 have u21:=t fun p=>o1151 g a7 a2 u12 p
 have u22:=f fun p=>o589 g u13 a4 p
 have u23:=f fun p=>o317 g p a0 u14
 have u24:=f fun p=>o394 g a0 u14 p
 have u25:=f fun p=>o5 g a8 u18 p
 have u26:=f fun p=>o190 g u19 u6 p
 have u27:=f fun p=>o192 g u19 u15 p
 have u28:=t fun p=>o760 g a6 u9 p u20
 have u29:=t fun p=>o1392 g u17 u24 u15 p
 have u30:=f fun p=>o559 g u28 p a4
 have u31:=t fun p=>o1153 g a7 a2 p u30
 have u32:=t fun p=>r81 g p a10 u22 u25 a5 a0 a7 u30 u29
 have u33:=f fun p=>o395 g a0 u31 p
 have u34:=f fun p=>o397 g a0 u31 p
 have u35:=f fun p=>o471 g p u32 a2
 have u36:=t fun p=>o1349 g u4 a2 u33 p
 have u37:=f fun p=>o1379 g u4 p u34 a5
 have u38:=t fun p=>o667 g u23 a9 u35 p
 have u39:=f fun p=>o583 g u8 u36 p
 have u40:=t fun p=>o1399 g u17 p u39 u3
 have u41:=f fun p=>o1456 g u29 p u39 u22
 have u42:=t fun p=>o184 g u21 u40 p
 have u43:=t fun p=>o660 g a8 p u37 u41
 have u44:=t fun p=>o1306 g u38 a1 p u41
 have u45:=f fun p=>o391 g a3 p u42
 have u46:=t fun p=>o976 g u43 u5 a9 p
 have u47:=t fun p=>o980 g u43 a6 u9 p
 have u48:=t fun p=>o981 g u43 a6 p u26
 have u49:=t fun p=>o985 g u43 p u45 u27
 have u50:=t fun p=>o1334 g u47 u44 p a5
 have u51:=f fun p=>o438 g u48 p u36
 have u52:=f fun p=>o357 g u49 p u50
 o1121 g u46 u52 u51 u16
private lemma r108 (g:Ctx):T g 4 9 11→F g 2 3 6→F g 8 13 14→T g 2 3 5→F g 1 2 5→F g 0 1 9→T g 10 11 14→F g 12 13 15→T g 9 11 12→F g 10 13 14→T g 3 4 6→F g 2 3 4→F g 6 8 12→F g 3 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 _a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=f fun p=>o63 g a3 p a1
 have u9:=f fun p=>o471 g p a0 a8
 have u10:=t fun p=>o1269 g a0 a8 p a12
 have u11:=f fun p=>o1110 g a10 p a13 u3
 have u12:=f fun p=>o229 g u5 p u3
 have u13:=f fun p=>o230 g u5 p u3
 have u14:=t fun p=>o765 g a4 u6 u4 p
 have u15:=f fun p=>o191 g u7 u3 p
 have u16:=f fun p=>o96 g a10 p u8
 have u17:=t fun p=>o723 g u2 a11 u9 p
 have u18:=f fun p=>o459 g a10 u10 p
 have u19:=f fun p=>o461 g a10 u10 p
 have u20:=f fun p=>o190 g u15 u3 p
 have u21:=f fun p=>o192 g u15 u12 p
 have u22:=t fun p=>o1267 g a0 a8 u16 p
 have u23:=t fun p=>o1349 g u1 a8 u18 p
 have u24:=f fun p=>o1379 g u1 p u19 a2
 have u25:=f fun p=>o583 g u5 u23 p
 have u26:=t fun p=>o1399 g u14 p u25 u0
 have u27:=f fun p=>o1456 g a6 p u25 a7
 have u28:=t fun p=>o184 g u22 u26 p
 have u29:=t fun p=>o660 g a5 p u24 u27
 have u30:=t fun p=>o1306 g u17 u11 p u27
 have u31:=f fun p=>o391 g a3 p u28
 have u32:=t fun p=>o976 g u29 u2 a11 p
 have u33:=t fun p=>o980 g u29 a4 u6 p
 have u34:=t fun p=>o981 g u29 a4 p u20
 have u35:=t fun p=>o985 g u29 p u31 u21
 have u36:=t fun p=>o1334 g u33 u30 p a2
 have u37:=f fun p=>o438 g u34 p u23
 have u38:=f fun p=>o357 g u35 p u36
 o1121 g u32 u38 u37 u13
private lemma r109 (g:Ctx):F g 6 8 10→T g 3 4 9→F g 0 4 9→F g 10 13 14→F g 0 2 3→F g 1 4 9→T g 3 6 8→F g 8 13 14→F g 3 7 8→F g 1 2 4→F g 4 9 11→T g 3 4 6→T g 10 11 14→F g 12 13 15→T g 6 9 15→T g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 _a9 a10 a11 a12 a13 _a14 a15=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o279 g a12 p a3
 have u8:=t fun p=>o1349 g u2 a15 a0 p
 have u9:=f fun p=>o200 g u0 u3 p
 have u10:=f fun p=>o229 g u5 p u3
 have u11:=f fun p=>o1020 g p a1 u6 u4
 have u12:=t fun p=>o704 g a2 a10 p u7
 have u13:=f fun p=>o583 g u5 u8 p
 have u14:=f fun p=>o203 g u9 u10 p
 have u15:=f fun p=>o8 g a4 u11 p
 have u16:=t fun p=>o1362 g u2 u12 p u13
 have u17:=f fun p=>o1456 g a12 p u13 a13
 have u18:=f fun p=>o462 g a11 p u16
 have u19:=t fun p=>o705 g a2 a10 p u17
 have u20:=t fun p=>o683 g u15 p u18 u14
 have u21:=t fun p=>o1451 g u19 p u13 u1
 have u22:=f fun p=>r68 g a1 u20 a0 a6 a4 a7 a5 u17 p a8
 have u23:=f fun p=>o469 g a1 p u21
 o701 g a2 u23 u22 a3
private lemma r110 (g:Ctx):F g 2 3 4→F g 10 13 14→F g 11 12 14→T g 2 3 5→T g 3 9 11→F g 8 13 14→T g 9 11 12→F g 1 2 5→F g 0 1 9→T g 8 12 13→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=t fun p=>o50 g a0 p a3
 have u12:=t fun p=>r56 g p a4
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=t fun p=>o1347 g u4 a6 u0 p
 have u16:=f fun p=>o20 g u5 a0 p
 have u17:=t fun p=>o715 g u5 a0 p a10
 have u18:=f fun p=>o200 g u0 u6 p
 have u19:=f fun p=>o229 g u8 p u6
 have u20:=f fun p=>o38 g a7 u9 p
 have u21:=t fun p=>o765 g a7 u9 u7 p
 have u22:=t fun p=>o766 g a7 u9 u7 p
 have u23:=f fun p=>o967 g p a7 u9 u7
 have u24:=t fun p=>o1134 g a4 p u10 u6
 have u25:=f fun p=>o408 g u11 p u2
 have u26:=t fun p=>o213 g u12 a6 p
 have u27:=f fun p=>o196 g u13 u1 p
 have u28:=f fun p=>o489 g p u15 a9
 have u29:=f fun p=>o589 g u15 a9 p
 have u30:=f fun p=>o203 g u18 u19 p
 have u31:=f fun p=>o5 g a8 u23 p
 have u32:=f fun p=>o315 g p a3 u24
 have u33:=f fun p=>o384 g a3 u24 p
 have u34:=f fun p=>r80 g a7 p u25 a4
 have u35:=f fun p=>o464 g u17 p u26
 have u36:=t fun p=>o760 g a7 u9 p u27
 have u37:=t fun p=>o767 g a7 u9 p u30
 have u38:=t fun p=>o661 g a8 p u34 u3
 have u39:=f fun p=>r107 g p u35 a6 a3 a9 a5 a7 a4 a8 a0 a2
 have u40:=f fun p=>o559 g u36 p a9
 have u41:=f fun p=>o173 g u37 p u33
 have u42:=t fun p=>o669 g u32 u39 p u27
 have u43:=t fun p=>o996 g u38 u20 p u40
 have u44:=t fun p=>o1392 g u21 u41 u19 p
 have u45:=f fun p=>r108 g p u39 a5 a3 a7 a8 u44 u29 a6 a1 u17 a0 u40 u28
 have u46:=t fun p=>o666 g u32 a0 p u45
 have u47:=t fun p=>r109 g p u46 u31 a1 u32 u23 u42 a5 u28 u16 u45 u17 u44 u29 u22 a6
 have u48:=t fun p=>o176 g u37 u47 p
 have u49:=f fun p=>o443 g u43 u47 p
 have u50:=f fun p=>o459 g u17 p u47
 have u51:=f fun p=>o388 g a3 p u48
 have u52:=f fun p=>o1431 g u14 p u49 a1
 r77 g u45 u50 u40 u32 u47 a4 u51 u23 u52 a2
private lemma r111 (g:Ctx):T g 9 11 13→T g 8 12 13→F g 4 5 6→T g 2 3 5→F g 0 1 9→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a5
 have u9:=f fun p=>r83 g p a5 a2
 have u10:=f fun p=>r100 g p a5 a2
 have u11:=f fun p=>r106 g p a3 a5 a2
 have u12:=t fun p=>o215 g u1 a0 p
 have u13:=f fun p=>o529 g p u1 a0
 have u14:=t fun p=>o1357 g u1 a0 u0 p
 have u15:=f fun p=>o200 g u0 u2 p
 have u16:=f fun p=>o229 g u4 p u2
 have u17:=f fun p=>o191 g u6 u2 p
 have u18:=t fun p=>o1134 g a5 p u6 u2
 have u19:=t fun p=>o265 g p u9 a0
 have u20:=t fun p=>o629 g p u11 u5 u3
 have u21:=t fun p=>o214 g u12 a0 p
 have u22:=f fun p=>o591 g u14 p u7
 have u23:=f fun p=>o203 g u15 u16 p
 have u24:=f fun p=>o190 g u17 u2 p
 have u25:=f fun p=>o192 g u17 u16 p
 have u26:=t fun p=>o66 g a3 u18 p
 have u27:=f fun p=>o384 g a3 u18 p
 have u28:=t fun p=>o213 g u8 u19 p
 have u29:=t fun p=>o1347 g u1 u19 u0 p
 have u30:=t fun p=>o767 g u11 u5 p u23
 have u31:=f fun p=>o448 g p u29 a1
 have u32:=f fun p=>o538 g p u29 a1
 have u33:=f fun p=>o173 g u30 p u27
 have u34:=t fun p=>o1129 g a5 p u32 u2
 have u35:=t fun p=>o1358 g u1 a0 u33 p
 have u36:=t fun p=>o58 g u26 u34 p
 have u37:=f fun p=>o594 g u35 p u7
 have u38:=f fun p=>o295 g u20 p u36
 have u39:=t fun p=>r110 g p u37 u10 a3 a5 u22 u19 u11 a4 a1 u13
 have u40:=t fun p=>o748 g u38 p a2 u3
 have u41:=f fun p=>r69 g u39 p a5 u31
 have u42:=t fun p=>o1125 g a5 u41 a2 p
 have u43:=t fun p=>o1126 g a5 u41 p u24
 have u44:=t fun p=>o1127 g a5 u41 p u25
 have u45:=f fun p=>o412 g u40 u43 p
 have u46:=f fun p=>o414 g u40 u44 p
 have u47:=t fun p=>o1314 g u42 u28 u45 p
 have u48:=t fun p=>o1324 g u42 u21 u46 p
 o583 g u4 u47 u48
private lemma r112 (g:Ctx):T g 8 10 13→T g 11 12 13→F g 3 4 5→T g 2 4 5→T g 6 9 14→T g 6 9 15→T g 3 9 13→F g 4 5 6→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1466 g p
 have u1:=t fun p=>o1468 g p
 have u2:=f fun p=>r63 g a2 a3 a4 p a5 a0 a6 a7 a8
 have u3:=f fun p=>o447 g p u1 a0
 have u4:=f fun p=>o195 g p a1 u2
 have u5:=f fun p=>o1044 g a3 p u3 u0
 o1188 g a6 a2 u5 u4
private lemma r113 (g:Ctx):T g 2 4 5→F g 12 13 15→T g 6 9 14→F g 1 3 9→F g 3 4 5→T g 5 6 12→T g 6 9 15→F g 4 5 6→T g 3 9 11→T g 2 3 4→F g 8 10 12→T g 5 6 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 _a9 a10 a11=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>o51 g p a4 a0
 have u11:=f fun p=>r83 g p a8 a7
 have u12:=f fun p=>r94 g a4 p a7 a8
 have u13:=f fun p=>o200 g u0 u4 p
 have u14:=t fun p=>o782 g p a4 a7 u5
 have u15:=f fun p=>o191 g u8 u4 p
 have u16:=t fun p=>o849 g a4 p u8 u1
 have u17:=f fun p=>o383 g u10 p u2
 have u18:=f fun p=>r104 g a4 p a8 u10 a7
 have u19:=f fun p=>o1452 g p u9 u11 a1
 have u20:=t fun p=>o1394 g a2 u13 p u12
 have u21:=f fun p=>o190 g u15 u4 p
 have u22:=t fun p=>o76 g a0 u16 p
 have u23:=t fun p=>o629 g p u18 u7 u5
 have u24:=t fun p=>o1126 g a8 a4 p u21
 have u25:=f fun p=>o428 g u22 p u6
 have u26:=f fun p=>o412 g a0 u24 p
 have u27:=t fun p=>o1129 g a8 p u25 u4
 have u28:=f fun p=>o1314 g a11 p u26 a10
 have u29:=f fun p=>o306 g p u14 u27
 have u30:=t fun p=>o1400 g a2 u28 p u3
 have u31:=t fun p=>o641 g u29 p u17 u5
 have u32:=t fun p=>o648 g u29 a3 p u19
 have u33:=f fun p=>o452 g p u20 u30
 have u34:=f fun p=>r112 g p u30 a4 a0 a2 a6 u32 a7 a8
 have u35:=f fun p=>o1327 g a5 p u26 u34
 have u36:=f fun p=>o1333 g p u30 u26 u34
 have u37:=f fun p=>o1407 g a2 p u35 a1
 have u38:=t fun p=>o854 g a4 p u36 u12
 have u39:=t fun p=>o649 g u29 a3 p u37
 have u40:=t fun p=>o1044 g a0 u38 p u4
 have u41:=t fun p=>o1210 g u39 p u36 u12
 have u42:=f fun p=>o300 g u23 p u40
 o969 g u31 u41 u42 u33
private lemma r114 (g:Ctx):F g 2 4 5→T g 7 8 13→F g 11 12 14→T g 5 6 8→F g 5 7 10→T g 2 3 5→T g 8 11 12→T g 6 9 15→T g 5 6 11→T g 6 9 14→T g 8 12 13→T g 2 9 11→T g 0 1 2→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>o181 g a8 u2 p
 have u9:=f fun p=>o200 g u0 u4 p
 have u10:=t fun p=>o748 g p a0 a13 u5
 have u11:=f fun p=>o1022 g p a0 a13 u5
 have u12:=f fun p=>o229 g u6 p u4
 have u13:=t fun p=>o1394 g a9 u9 p a2
 have u14:=f fun p=>o295 g a12 u10 p
 have u15:=t fun p=>o1055 g a11 u14 p u4
 have u16:=t fun p=>o1056 g a11 u14 p u12
 have u17:=f fun p=>o535 g u15 u6 p
 have u18:=f fun p=>o538 g u15 p a10
 have u19:=f fun p=>o540 g u15 a1 p
 have u20:=f fun p=>o1312 g a8 p u7 u18
 have u21:=f fun p=>o1315 g u8 p u7 u18
 have u22:=t fun p=>o1390 g a9 u0 u18 p
 have u23:=t fun p=>o1400 g a9 u20 p u1
 have u24:=t fun p=>o1419 g a7 u20 a2 p
 have u25:=t fun p=>o737 g u3 u11 p u21
 have u26:=f fun p=>o544 g p u13 u23
 have u27:=t fun p=>o1446 g u22 u24 u17 p
 have u28:=t fun p=>o1134 g u25 p u7 u4
 have u29:=f fun p=>o1037 g a5 p u14 u26
 have u30:=f fun p=>o543 g u16 p u27
 have u31:=f fun p=>o315 g p a5 u28
 have u32:=f fun p=>o1319 g a3 p a4 u30
 have u33:=f fun p=>o1332 g p u23 a4 u30
 have u34:=f fun p=>o1405 g a9 p u32 u19
 have u35:=f fun p=>o1210 g p u29 u33 a2
 o678 g u31 u11 u35 u34
private lemma r115 (g:Ctx):F g 3 4 5→F g 12 13 15→F g 1 3 9→T g 2 4 5→T g 5 6 12→T g 6 9 15→F g 4 5 6→T g 3 9 11→T g 6 9 14→F g 8 10 12→T g 5 6 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>r113 g a3 a1 a8 a2 a0 a4 a5 a6 a7 p a9 a10
 o713 g u0 u1 a0 a6
private lemma r116 (g:Ctx):F g 7 10 13→F g 8 10 12→T g 4 5 7→F g 3 7 8→F g 1 3 9→T g 2 4 5→T g 5 6 12→T g 6 9 15→F g 4 5 6→T g 3 9 11→T g 6 9 14→F g 3 4 9→T g 5 6 11→F g 5 7 10→T g 7 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>r100 g p a9 a8
 have u4:=f fun p=>o1326 g a6 p a13 a0
 have u5:=f fun p=>o242 g p a14 a0
 have u6:=f fun p=>o200 g u0 u2 p
 have u7:=f fun p=>o1313 g a12 p a13 u5
 have u8:=t fun p=>o1394 g a10 u6 p u3
 have u9:=t fun p=>o1400 g a10 u7 p u1
 have u10:=f fun p=>o595 g u8 u9 p
 have u11:=f fun p=>o1332 g p u9 a13 a0
 have u12:=f fun p=>o1407 g a10 p u4 u10
 have u13:=t fun p=>r115 g p u10 a4 a5 a6 a7 a8 a9 a10 a1 a12
 have u14:=f fun p=>o327 g p u13 a2
 have u15:=f fun p=>o1108 g u13 p a3 u2
 have u16:=t fun p=>o693 g u14 a11 p u12
 o1298 g u16 u15 u11 u3
private lemma r117 (g:Ctx):F g 8 10 13→T g 2 4 5→F g 3 4 9→T g 4 5 7→T g 8 12 13→F g 4 5 6→T g 3 9 11→T g 2 3 5→T g 1 9 11→T g 5 6 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=f fun p=>o409 g a1 a3 p
 have u9:=f fun p=>o410 g a1 a3 p
 have u10:=f fun p=>o411 g a1 a3 p
 have u11:=f fun p=>o254 g p a4 a0
 have u12:=f fun p=>r100 g p a6 a5
 have u13:=f fun p=>r106 g p a7 a6 a5
 have u14:=f fun p=>o148 g a5 u3 p
 have u15:=f fun p=>o229 g u4 p u2
 have u16:=t fun p=>o1134 g a6 p u6 u2
 have u17:=f fun p=>o190 g u9 u2 p
 have u18:=f fun p=>o174 g a9 p u10
 have u19:=t fun p=>o629 g p u13 u5 u3
 have u20:=t fun p=>o765 g u13 u5 u3 p
 have u21:=t fun p=>o766 g u13 u5 u3 p
 have u22:=f fun p=>o963 g p u13 u5 u3
 have u23:=f fun p=>o965 g p u13 u5 u3
 have u24:=t fun p=>o980 g a8 u13 u5 p
 have u25:=f fun p=>o147 g u14 u3 p
 have u26:=f fun p=>o192 g u9 u15 p
 have u27:=t fun p=>o66 g a7 u16 p
 have u28:=t fun p=>o981 g a8 u13 p u17
 have u29:=t fun p=>o1395 g u20 u18 p u0
 have u30:=t fun p=>o182 g p u26 u24
 have u31:=f fun p=>o401 g u27 p u4
 have u32:=f fun p=>o440 g u28 p a4
 have u33:=t fun p=>r116 g p u11 a3 u31 u23 a1 a9 u21 a5 a6 u20 a2 u24 u8 u29
 have u34:=f fun p=>o594 g u33 p u7
 have u35:=t fun p=>o1397 g u20 p a0 u34
 have u36:=t fun p=>o176 g u30 u35 p
 have u37:=f fun p=>o388 g a7 p u36
 have u38:=t fun p=>o984 g a8 p u37 u17
 have u39:=t fun p=>r79 g p u21 a0 u20 u33 a4 u19 u22 a5 a6 u37 u36
 have u40:=f fun p=>o307 g p u38 u16
 have u41:=f fun p=>o350 g p u39 a3
 have u42:=f fun p=>o371 g p u39 a3
 have u43:=t fun p=>o637 g u40 u41 p u25
 have u44:=t fun p=>o640 g u40 u41 a2 p
 have u45:=t fun p=>o976 g a8 u1 u42 p
 have u46:=f fun p=>o1109 g u43 p u37 u17
 have u47:=f fun p=>o1144 g u45 p u37 u32
 have u48:=t fun p=>o1300 g u44 u46 p u12
 have u49:=t fun p=>o1303 g u44 u47 p u0
 o563 g u24 u48 u49
private lemma r118 (g:Ctx):F g 2 3 4→F g 5 8 10→T g 8 12 13→T g 10 11 14→T g 5 6 11→F g 11 12 14→F g 6 11 14→F g 3 7 8→F g 3 4 9→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1466 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>o715 g u0 a0 p a9
 have u5:=t fun p=>o722 g u0 a0 a8 p
 have u6:=t fun p=>o723 g u0 a0 a8 p
 have u7:=f fun p=>o1110 g u4 p a7 u1
 have u8:=t fun p=>o1300 g u5 u7 p a5
 have u9:=t fun p=>o1306 g u6 u7 a6 p
 have u10:=t fun p=>o1312 g a4 u8 u3 p
 have u11:=t fun p=>o1314 g a4 u8 a1 p
 have u12:=f fun p=>o589 g u10 a2 p
 have u13:=f fun p=>o583 g u2 u11 p
 o1456 g a3 u9 u13 u12
private lemma r119 (g:Ctx):F g 8 13 14→T g 4 5 7→F g 4 5 6→T g 3 9 11→T g 5 6 12→T g 8 12 13→F g 3 4 9→T g 2 3 5→T g 1 9 11→T g 2 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r83 g p a3 a2
 have u10:=f fun p=>r100 g p a3 a2
 have u11:=f fun p=>r106 g p a7 a3 a2
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=f fun p=>o200 g u0 u3 p
 have u14:=f fun p=>o148 g a2 u4 p
 have u15:=f fun p=>o229 g u5 p u3
 have u16:=f fun p=>o230 g u5 p u3
 have u17:=f fun p=>o191 g u7 u3 p
 have u18:=t fun p=>o1058 g a9 p u7 u3
 have u19:=t fun p=>o1134 g a3 p u7 u3
 have u20:=t fun p=>o1318 g a4 u7 u3 p
 have u21:=t fun p=>o248 g p u9 a5
 have u22:=t fun p=>o629 g p u11 u6 u4
 have u23:=t fun p=>o765 g u11 u6 u4 p
 have u24:=t fun p=>o766 g u11 u6 u4 p
 have u25:=t fun p=>o980 g a8 u11 u6 p
 have u26:=f fun p=>o196 g u12 u1 p
 have u27:=f fun p=>o147 g u14 u4 p
 have u28:=f fun p=>o203 g u13 u15 p
 have u29:=f fun p=>o190 g u17 u3 p
 have u30:=f fun p=>o192 g u17 u15 p
 have u31:=t fun p=>o64 g a7 u18 p
 have u32:=f fun p=>o315 g p a7 u19
 have u33:=f fun p=>o384 g a7 u19 p
 have u34:=f fun p=>o598 g u21 p u8
 have u35:=t fun p=>o1391 g u23 u0 p a0
 have u36:=t fun p=>o760 g u11 u6 p u26
 have u37:=t fun p=>o183 g p u28 u25
 have u38:=t fun p=>o981 g a8 u11 p u29
 have u39:=f fun p=>o401 g u31 p u5
 have u40:=t fun p=>r114 g p u35 u10 u36 u33 a7 u20 u24 u25 u23 a5 a9 u22 a2
 have u41:=f fun p=>o173 g u37 p u33
 have u42:=t fun p=>r117 g p u40 a6 a1 a5 a2 a3 a7 a8 a4
 have u43:=t fun p=>o1392 g u23 u41 u15 p
 have u44:=f fun p=>o439 g u38 p u42
 have u45:=f fun p=>o447 g p u5 u42
 have u46:=t fun p=>o1135 g a3 p u44 u16
 have u47:=f fun p=>o1043 g p a3 u45 u3
 have u48:=f fun p=>o390 g a7 u46 p
 have u49:=t fun p=>o677 g u32 u47 p u34
 have u50:=f fun p=>o1334 g u25 p u48 a0
 have u51:=t fun p=>r118 g p u44 a5 u43 u25 u10 u50 u39 a6 u27
 have u52:=f fun p=>o371 g u51 p a1
 have u53:=t fun p=>o1127 g a3 u52 p u30
 have u54:=f fun p=>r112 g u42 p u52 u40 u23 u24 u49 a2 a3
 have u55:=f fun p=>o414 g u40 u53 p
 have u56:=t fun p=>o1400 g u23 p u54 u2
 have u57:=f fun p=>o184 g a4 p u55
 have u58:=t fun p=>o1314 g u25 u56 u44 p
 have u59:=t fun p=>o1399 g u23 u57 p u2
 o583 g u5 u58 u59
private lemma r120 (g:Ctx):T g 8 12 13→T g 2 3 5→F g 4 5 6→T g 3 9 11→F g 0 1 9→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r56 g p a3
 have u9:=f fun p=>r83 g p a3 a2
 have u10:=f fun p=>r100 g p a3 a2
 have u11:=f fun p=>r106 g p a1 a3 a2
 have u12:=f fun p=>r111 g p a0 a2 a1 a4 a3
 have u13:=f fun p=>o200 g u0 u2 p
 have u14:=t fun p=>o1134 g a3 p u6 u2
 have u15:=t fun p=>o1353 g u8 u0 u2 p
 have u16:=t fun p=>o661 g a4 p u9 u1
 have u17:=f fun p=>o286 g u10 u1 p
 have u18:=t fun p=>o629 g p u11 u5 u3
 have u19:=t fun p=>o765 g u11 u5 u3 p
 have u20:=f fun p=>o963 g p u11 u5 u3
 have u21:=f fun p=>o967 g p u11 u5 u3
 have u22:=t fun p=>o66 g a1 u14 p
 have u23:=f fun p=>o315 g p a1 u14
 have u24:=f fun p=>o386 g a1 u14 p
 have u25:=t fun p=>o257 g u15 a0 p
 have u26:=t fun p=>o994 g u16 u11 u5 p
 have u27:=t fun p=>o659 g a4 p u12 u17
 have u28:=t fun p=>o1394 g u19 u13 p u10
 have u29:=t fun p=>o780 g u20 p u12 u17
 have u30:=t fun p=>o807 g u21 p u12 u17
 have u31:=f fun p=>o401 g u22 p u4
 have u32:=f fun p=>o174 g u26 p u24
 have u33:=t fun p=>o980 g u27 u11 u5 p
 have u34:=t fun p=>o1260 g u30 p u6 u2
 have u35:=f fun p=>o1113 g p u30 u31 u2
 have u36:=t fun p=>o1395 g u19 u32 p u1
 have u37:=t fun p=>r119 g p u34 a2 a3 u26 a0 u35 a1 u27 u29
 have u38:=f fun p=>o549 g p u37 u7
 have u39:=f fun p=>o591 g p u37 u7
 have u40:=f fun p=>o169 g p u25 u38
 have u41:=f fun p=>o236 g u4 p u39
 have u42:=f fun p=>o238 g p u36 u39
 have u43:=f fun p=>o1325 g u26 p u6 u39
 have u44:=f fun p=>r117 g u41 p u35 u34 a0 a2 a3 a1 u27 u26
 have u45:=f fun p=>o1312 g u33 p u6 u42
 have u46:=t fun p=>o748 g p u44 a2 u3
 have u47:=f fun p=>o1022 g p u44 a2 u3
 have u48:=t fun p=>o1400 g u19 u45 p u1
 have u49:=f fun p=>o296 g u18 u46 p
 have u50:=f fun p=>o595 g u28 u48 p
 have u51:=f fun p=>o1331 g p u48 u6 u39
 have u52:=f fun p=>o1038 g a1 p u49 u40
 have u53:=f fun p=>o1407 g u19 p u43 u50
 have u54:=f fun p=>o1210 g p u52 u51 u10
 o678 g u23 u47 u54 u53
private lemma r121 (g:Ctx):F g 2 4 5→T g 7 10 12→T g 3 9 11→T g 5 8 10→F g 4 5 6→T g 2 3 5→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=f fun p=>o52 g a5 p a0
 have u9:=f fun p=>r106 g p a5 a2 a4
 have u10:=t fun p=>o748 g p a0 a4 u4
 have u11:=t fun p=>o821 g a0 a4 u4 p
 have u12:=f fun p=>o229 g u5 p u3
 have u13:=f fun p=>o191 g u7 u3 p
 have u14:=t fun p=>o1134 g a2 p u7 u3
 have u15:=t fun p=>o629 g p u9 u6 u4
 have u16:=t fun p=>o1388 g u11 u0 u1 p
 have u17:=f fun p=>o190 g u13 u3 p
 have u18:=t fun p=>o66 g a5 u14 p
 have u19:=f fun p=>o295 g u15 u10 p
 have u20:=t fun p=>o1126 g a2 u8 p u17
 have u21:=f fun p=>o58 g u18 p u19
 have u22:=f fun p=>o516 g u20 a3 p
 have u23:=t fun p=>o1130 g a2 u21 p u12
 have u24:=t fun p=>o1438 g u16 u22 p u2
 o541 g u23 a1 u24
private lemma r122 (g:Ctx):T g 10 12 13→F g 10 13 14→F g 8 12 13→F g 3 7 8→F g 3 5 8→F g 1 2 5→F g 1 2 4→F g 4 8 9→F g 4 6 9→F g 0 1 9→T g 3 9 11→T g 3 4 5→T g 7 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 _a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=f fun p=>o255 g p a0 a2
 have u10:=f fun p=>o450 g p a12 a0
 have u11:=f fun p=>o592 g a12 a0 p
 have u12:=t fun p=>o1139 g a10 a3 u1 p
 have u13:=t fun p=>o1422 g a12 a0 u4 p
 have u14:=f fun p=>o229 g u6 p u4
 have u15:=t fun p=>o765 g a5 u7 u5 p
 have u16:=f fun p=>o967 g p a5 u7 u5
 have u17:=f fun p=>o191 g u8 u4 p
 have u18:=t fun p=>o1134 g a10 p u8 u4
 have u19:=f fun p=>o91 g p u6 u10
 have u20:=f fun p=>o1309 g p u12 u8 u4
 have u21:=f fun p=>o1431 g u12 p u9 a1
 have u22:=f fun p=>o258 g u13 p a2
 have u23:=t fun p=>o1388 g u15 u0 u1 p
 have u24:=t fun p=>o1389 g u15 u0 u4 p
 have u25:=f fun p=>o5 g a9 u16 p
 have u26:=f fun p=>o190 g u17 u4 p
 have u27:=f fun p=>o192 g u17 u14 p
 have u28:=f fun p=>r69 g p a11 a10 u19
 have u29:=t fun p=>o728 g u3 p a4 u20
 have u30:=t fun p=>o1400 g u15 p u22 u2
 have u31:=f fun p=>o1442 g u23 p a2 u11
 have u32:=f fun p=>o1445 g u24 p a2 u11
 have u33:=t fun p=>o715 g u3 u28 p a8
 have u34:=t fun p=>o718 g u3 u28 p a7
 have u35:=f fun p=>o315 g p u29 u18
 have u36:=t fun p=>o660 g a9 p u21 u32
 have u37:=t fun p=>o705 g u25 p u21 u32
 have u38:=f fun p=>o464 g u33 p u30
 have u39:=f fun p=>o8 g u35 u28 p
 have u40:=t fun p=>o980 g u36 a5 u7 p
 have u41:=t fun p=>o982 g u36 a5 p u27
 have u42:=t fun p=>o984 g u36 p a4 u26
 have u43:=f fun p=>o1047 g p u37 u19 u4
 have u44:=f fun p=>o1111 g p u37 a4 u26
 have u45:=f fun p=>o442 g u41 p a0
 have u46:=t fun p=>o684 g u39 u43 p u31
 have u47:=t fun p=>o667 g u35 u28 u44 p
 have u48:=t fun p=>o1302 g u46 p a2 u2
 have u49:=t fun p=>o1306 g u47 u38 p u32
 have u50:=t fun p=>o1140 g u34 u48 p u45
 have u51:=t fun p=>o1335 g u40 u49 p a1
 o359 g u42 u50 u51
private lemma r123 (g:Ctx):T g 2 3 5→F g 0 1 9→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>r83 g p a2 a3
 have u11:=f fun p=>r106 g p a0 a2 a3
 have u12:=f fun p=>r120 g p a0 a3 a2 a1
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o1346 g u3 u0 u1 p
 have u15:=f fun p=>o148 g a3 u5 p
 have u16:=f fun p=>o230 g u6 p u4
 have u17:=f fun p=>o191 g u8 u4 p
 have u18:=t fun p=>o1134 g a2 p u8 u4
 have u19:=t fun p=>o661 g a1 p u10 u2
 have u20:=t fun p=>o765 g u11 u7 u5 p
 have u21:=f fun p=>o967 g p u11 u7 u5
 have u22:=f fun p=>o196 g u13 u1 p
 have u23:=f fun p=>o1309 g p u14 u8 u4
 have u24:=f fun p=>o1432 g u14 p u12 u2
 have u25:=f fun p=>o147 g u15 u5 p
 have u26:=f fun p=>o190 g u17 u4 p
 have u27:=t fun p=>o66 g a0 u18 p
 have u28:=f fun p=>o315 g p a0 u18
 have u29:=f fun p=>o384 g a0 u18 p
 have u30:=f fun p=>o386 g a0 u18 p
 have u31:=t fun p=>o994 g u19 u11 u7 p
 have u32:=t fun p=>o1388 g u20 u0 u1 p
 have u33:=t fun p=>o1398 g u20 p u12 u2
 have u34:=t fun p=>o760 g u11 u7 p u22
 have u35:=f fun p=>o154 g u15 u23 p
 have u36:=f fun p=>o401 g u27 p u6
 have u37:=f fun p=>o174 g u31 p u30
 have u38:=t fun p=>o178 g u31 u33 p
 have u39:=t fun p=>o1310 g u34 u33 u29 p
 have u40:=t fun p=>o1395 g u20 u37 p u2
 have u41:=f fun p=>o389 g a0 p u38
 have u42:=t fun p=>o242 g u39 u40 p
 have u43:=t fun p=>o1135 g a2 u41 p u16
 have u44:=f fun p=>o594 g u42 p u9
 have u45:=t fun p=>r121 g p u39 a2 u43 a3 a0
 have u46:=f fun p=>o34 g p u45 u11
 have u47:=f fun p=>o412 g u45 p u43
 have u48:=t fun p=>o1126 g a2 p u47 u26
 have u49:=f fun p=>r122 g p u44 u12 u36 u41 u11 u46 u35 u25 a1 a2 u48 u39
 have u50:=t fun p=>o1438 g u32 p u49 u2
 have u51:=f fun p=>o446 g p u6 u50
 have u52:=f fun p=>o557 g u34 p u50
 have u53:=f fun p=>r69 g p u48 a2 u51
 have u54:=t fun p=>o1138 g a2 p u52 u16
 have u55:=t fun p=>o665 g u28 u53 p u25
 have u56:=f fun p=>o396 g p u54 u33
 have u57:=f fun p=>o460 g u55 p u33
 have u58:=t fun p=>o801 g p u57 u52 u16
 have u59:=f fun p=>o1263 g p u57 u52 u16
 have u60:=f fun p=>o913 g p u58 u28 u56
 o654 g u60 u21 u59 u24
private lemma r124 (g:Ctx):F g 0 1 9→T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>r83 g p a1 a2
 have u10:=f fun p=>r100 g p a1 a2
 have u11:=f fun p=>r123 g p a0 a1 a2
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=f fun p=>o200 g u0 u5 p
 have u14:=f fun p=>o229 g u7 p u5
 have u15:=t fun p=>o661 g a0 p u9 u2
 have u16:=f fun p=>o23 g u4 u11 p
 have u17:=t fun p=>o727 g u4 u11 p u6
 have u18:=f fun p=>o196 g u12 u1 p
 have u19:=f fun p=>o203 g u13 u14 p
 have u20:=t fun p=>o765 g u16 u8 u6 p
 have u21:=t fun p=>o760 g u16 u8 p u18
 have u22:=t fun p=>o767 g u16 u8 p u19
 have u23:=t fun p=>o1394 g u20 u13 p u10
 have u24:=f fun p=>o475 g u17 u21 p
 have u25:=f fun p=>o477 g u17 u22 p
 have u26:=t fun p=>o1399 g u20 u25 p u2
 have u27:=f fun p=>o583 g u7 p u26
 have u28:=f fun p=>o1349 g u3 p u24 u27
 have u29:=t fun p=>o49 g p u28 u15
 have u30:=t fun p=>o980 g u29 u16 u8 p
 have u31:=f fun p=>o479 g u17 u30 p
 have u32:=t fun p=>o1115 g u17 u30 p u5
 have u33:=t fun p=>o1400 g u20 u31 p u2
 have u34:=f fun p=>o401 g p u32 u7
 have u35:=f fun p=>o493 g p u23 u33
 o977 g u29 u4 u34 u35
private lemma r125 (g:Ctx):T g 3 7 8→F g 11 12 14→T g 2 5 7→T g 0 1 9→F g 4 6 9→T g 0 1 4→T g 2 4 5→F g 6 7 10→T g 4 9 12→T g 5 6 8→T g 8 9 14→False:=
 fun a0 a1 a2 a3 _a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>o130 g a0 u5 p
 have u8:=f fun p=>o363 g p a0 u5
 have u9:=f fun p=>o401 g p a0 u5
 have u10:=f fun p=>o487 g a0 u5 p
 have u11:=f fun p=>o488 g a0 u5 p
 have u12:=t fun p=>o925 g a3 p u6 u4
 have u13:=f fun p=>o26 g u2 u8 p
 have u14:=f fun p=>o64 g p a2 u9
 have u15:=f fun p=>o955 g p a2 u2 u9
 have u16:=t fun p=>o1438 g a10 u10 p u0
 have u17:=t fun p=>o12 g u12 a2 p
 have u18:=f fun p=>o324 g u12 a2 p
 have u19:=t fun p=>o727 g u2 u14 p u4
 have u20:=t fun p=>o765 g u15 u6 u4 p
 have u21:=f fun p=>o491 g u7 p u16
 have u22:=f fun p=>o326 g u17 p u5
 have u23:=f fun p=>o475 g u19 a9 p
 have u24:=t fun p=>o1271 g a8 p u18 u21
 have u25:=f fun p=>o1348 g u1 p a7 u21
 have u26:=f fun p=>o983 g p u13 u22 u3
 have u27:=f fun p=>o1044 g a6 p u22 u3
 have u28:=t fun p=>o1397 g u20 u23 u11 p
 have u29:=f fun p=>o310 g a5 p u24
 have u30:=t fun p=>o814 g u26 u25 p u0
 have u31:=f fun p=>o492 g u7 p u28
 have u32:=t fun p=>o800 g u29 u27 p a1
 o1332 g u32 u30 u18 u31
private lemma r126 (g:Ctx):T g 11 12 13→F g 1 2 5→T g 3 5 7→T g 0 1 9→F g 2 3 4→F g 11 12 14→F g 3 7 8→T g 6 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>o224 g a7 a0 p
 have u9:=f fun p=>o563 g p a7 a0
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=f fun p=>o575 g u2 p a0
 have u12:=f fun p=>o200 g u0 u4 p
 have u13:=f fun p=>o229 g u6 p u4
 have u14:=f fun p=>o967 g p a1 u7 u5
 have u15:=t fun p=>o223 g u8 a0 p
 have u16:=f fun p=>o980 g p a1 u7 u9
 have u17:=f fun p=>o196 g u10 u1 p
 have u18:=f fun p=>o203 g u12 u13 p
 have u19:=t fun p=>o805 g u14 p u11 a5
 have u20:=t fun p=>o815 g u16 u11 a5 p
 have u21:=t fun p=>o760 g a1 u7 p u17
 have u22:=t fun p=>o767 g a1 u7 p u18
 have u23:=f fun p=>o1113 g p u19 a6 u4
 have u24:=t fun p=>o922 g a3 p a4 u23
 have u25:=f fun p=>o315 g u24 p a2
 have u26:=t fun p=>o727 g u3 u25 p u5
 have u27:=f fun p=>o475 g u26 u21 p
 have u28:=f fun p=>o478 g u26 u22 p
 have u29:=f fun p=>o481 g u26 p u15
 have u30:=t fun p=>o1368 g a7 a0 u27 p
 have u31:=t fun p=>o770 g a1 u7 u29 p
 have u32:=f fun p=>o587 g u6 u30 p
 o1412 g u31 u20 u28 u32
private lemma r127 (g:Ctx):F g 6 8 10→T g 9 11 12→T g 0 1 9→F g 2 3 4→F g 3 7 8→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=f fun p=>o404 g p a5 a1
 have u12:=t fun p=>o1154 g a5 a1 a4 p
 have u13:=f fun p=>o198 g u0 a0 p
 have u14:=f fun p=>o485 g p u3 a1
 have u15:=t fun p=>o1349 g u3 a1 a0 p
 have u16:=t fun p=>o735 g u4 p a4 u1
 have u17:=f fun p=>o200 g u0 u5 p
 have u18:=f fun p=>o229 g u7 p u5
 have u19:=f fun p=>o230 g u7 p u5
 have u20:=t fun p=>o1134 g a5 p u9 u5
 have u21:=t fun p=>o921 g a2 p u4 u11
 have u22:=f fun p=>o583 g u7 u15 p
 have u23:=f fun p=>o584 g u7 u15 p
 have u24:=f fun p=>o203 g u17 u18 p
 have u25:=t fun p=>o1138 g a5 p a0 u19
 have u26:=t fun p=>o65 g u16 u20 p
 have u27:=f fun p=>o282 g u23 u2 p
 have u28:=f fun p=>o298 g u21 p u26
 have u29:=t fun p=>o765 g u28 u8 u6 p
 have u30:=t fun p=>o767 g u28 u8 p u24
 have u31:=f fun p=>o967 g p u28 u8 u6
 have u32:=t fun p=>o1392 g u29 u13 u18 p
 have u33:=t fun p=>o1393 g u29 u13 p u27
 have u34:=t fun p=>o1399 g u29 p u22 u2
 have u35:=t fun p=>o234 g u7 u33 p
 have u36:=f fun p=>o477 g p u30 u34
 have u37:=f fun p=>o591 g u35 p u10
 have u38:=t fun p=>o727 g u4 p u36 u6
 have u39:=f fun p=>o315 g p u38 u20
 have u40:=t fun p=>o922 g a2 u39 a3 p
 have u41:=t fun p=>o923 g a2 u39 p u14
 have u42:=f fun p=>o471 g u40 p a1
 have u43:=f fun p=>o396 g u41 u25 p
 have u44:=f fun p=>o397 g u41 u25 p
 have u45:=t fun p=>o1398 g u29 u43 p u2
 have u46:=f fun p=>o1379 g u3 p u44 u37
 have u47:=f fun p=>o589 g u12 u45 p
 have u48:=t fun p=>o808 g u31 u42 u46 p
 o1456 g u32 u48 u22 u47
private lemma r128 (g:Ctx):F g 1 9 11→T g 3 9 11→F g 3 7 8→T g 0 1 9→F g 2 3 4→F g 11 12 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=t fun p=>o1139 g a1 a2 u1 p
 have u13:=t fun p=>o814 g a0 p a5 u2
 have u14:=t fun p=>o735 g u4 p a2 u1
 have u15:=f fun p=>o200 g u0 u5 p
 have u16:=f fun p=>o1119 g p u3 a2 u5
 have u17:=f fun p=>o229 g u7 p u5
 have u18:=t fun p=>o925 g a3 p u8 u6
 have u19:=t fun p=>o1134 g a1 p u9 u5
 have u20:=f fun p=>o196 g u11 u1 p
 have u21:=f fun p=>o404 g p a1 u13
 have u22:=t fun p=>r127 g p u13 a3 a4 a2 a1
 have u23:=f fun p=>o203 g u15 u17 p
 have u24:=t fun p=>o65 g u14 u19 p
 have u25:=t fun p=>o921 g a3 p u4 u21
 have u26:=f fun p=>o324 g u18 u24 p
 have u27:=f fun p=>o298 g u25 p u24
 have u28:=t fun p=>o760 g u27 u8 p u20
 have u29:=t fun p=>o765 g u27 u8 u6 p
 have u30:=t fun p=>o767 g u27 u8 p u23
 have u31:=f fun p=>o967 g p u27 u8 u6
 have u32:=f fun p=>o475 g p u28 u22
 have u33:=f fun p=>o502 g p u28 u22
 have u34:=f fun p=>o557 g u28 u22 p
 have u35:=f fun p=>o558 g u28 u22 p
 have u36:=t fun p=>o1388 g u29 u0 u1 p
 have u37:=t fun p=>o1389 g u29 u0 u5 p
 have u38:=f fun p=>o173 g u30 p u26
 have u39:=t fun p=>o727 g u4 p u32 u6
 have u40:=f fun p=>r80 g u27 p u33 a1
 have u41:=t fun p=>o1438 g u36 u34 p u2
 have u42:=t fun p=>o1348 g u3 u13 u38 p
 have u43:=f fun p=>o315 g p u39 u19
 have u44:=t fun p=>o809 g u31 p u40 u2
 have u45:=t fun p=>o243 g u42 u41 p
 have u46:=f fun p=>o592 g u42 u41 p
 have u47:=t fun p=>o922 g a3 u43 a4 p
 have u48:=t fun p=>o923 g a3 u43 p u16
 have u49:=f fun p=>o594 g u45 p u10
 have u50:=f fun p=>o471 g u47 p u13
 have u51:=f fun p=>o395 g u48 p u22
 have u52:=f fun p=>o1431 g u12 p u35 u49
 have u53:=t fun p=>o1142 g u47 u44 u51 p
 have u54:=t fun p=>o808 g u31 u50 u52 p
 have u55:=f fun p=>o559 g u28 u53 p
 o1445 g u37 u54 u55 u46
private lemma r129 (g:Ctx):T g 3 9 11→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r56 g p a0
 have u10:=f fun p=>r83 g p a0 a1
 have u11:=f fun p=>r100 g p a0 a1
 have u12:=t fun p=>r124 g p a0 a1
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=f fun p=>o200 g u0 u4 p
 have u15:=f fun p=>o148 g a1 u5 p
 have u16:=f fun p=>o229 g u6 p u4
 have u17:=f fun p=>o191 g u8 u4 p
 have u18:=t fun p=>o1134 g a0 p u8 u4
 have u19:=t fun p=>o925 g u12 p u7 u5
 have u20:=t fun p=>o926 g u12 p a1 u5
 have u21:=t fun p=>o927 g u12 p u8 u1
 have u22:=f fun p=>o196 g u13 u1 p
 have u23:=f fun p=>o147 g u15 u5 p
 have u24:=f fun p=>o203 g u14 u16 p
 have u25:=f fun p=>o190 g u17 u4 p
 have u26:=t fun p=>r101 g p u18
 have u27:=t fun p=>o11 g u19 u21 p
 have u28:=t fun p=>o15 g u20 u21 p
 have u29:=f fun p=>o324 g u19 u26 p
 have u30:=f fun p=>o326 g u27 p u6
 have u31:=f fun p=>o333 g u28 p u6
 have u32:=f fun p=>o1043 g p a0 u30 u4
 have u33:=t fun p=>o1129 g a0 p u31 u4
 have u34:=f fun p=>o29 g u3 u32 p
 have u35:=t fun p=>o921 g u12 p u3 u32
 have u36:=f fun p=>o28 g u34 u32 p
 have u37:=f fun p=>o298 g u35 p u26
 have u38:=t fun p=>o4 g p u36 u12
 have u39:=t fun p=>o760 g u37 u7 p u22
 have u40:=t fun p=>o765 g u37 u7 u5 p
 have u41:=t fun p=>o767 g u37 u7 p u24
 have u42:=f fun p=>o967 g p u37 u7 u5
 have u43:=f fun p=>o306 g u38 p u33
 have u44:=t fun p=>o1388 g u40 u0 u1 p
 have u45:=f fun p=>o173 g u41 p u29
 have u46:=t fun p=>o6 g p u42 u12
 have u47:=t fun p=>o809 g u42 p u10 u2
 have u48:=f fun p=>o18 g u3 u43 p
 have u49:=t fun p=>o782 g u43 p a1 u5
 have u50:=t fun p=>o748 g u48 p a1 u5
 have u51:=f fun p=>r69 g p u49 a0 u30
 have u52:=f fun p=>r125 g p u11 u26 u12 u23 u46 u50 u45 u47 u39 u44
 have u53:=t fun p=>o715 g u3 u51 p u23
 have u54:=f fun p=>o1110 g u53 p u52 u4
 have u55:=t fun p=>r66 g p u54 u52 u51 u42 u11 u9
 have u56:=f fun p=>r126 g p u37 u18 u12 u51 u11 u52 u55
 have u57:=t fun p=>r128 g p a0 u52 u12 u51 u56
 have u58:=t fun p=>o935 g u12 u57 p u4
 have u59:=t fun p=>o980 g u57 u37 u7 p
 have u60:=t fun p=>o981 g u57 u37 p u25
 have u61:=f fun p=>o334 g u58 u6 p
 have u62:=f fun p=>o325 g u19 u60 p
 o1314 g u59 u55 u62 u61
private lemma r130 (g:Ctx):F g 8 9 14→F g 3 7 8→F g 2 3 4→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>o1198 g p a1 u1 a0
 have u7:=f fun p=>o1388 g p u0 u1 a0
 have u8:=t fun p=>o837 g p u5 u1 a0
 have u9:=t fun p=>o606 g p u2 a2 u6
 have u10:=t fun p=>o765 g p u4 u3 u7
 o298 g u9 u10 u8
private lemma r131 (g:Ctx):F g 6 9 14→F g 2 3 4→F g 3 9 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1460 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>o126 g p u1 a2
 have u7:=f fun p=>o216 g u1 p a0
 have u8:=f fun p=>o217 g u1 p a0
 have u9:=t fun p=>o765 g p u4 u3 a0
 have u10:=t fun p=>o733 g u2 p u6 u7
 have u11:=t fun p=>o739 g u2 p a2 u8
 have u12:=f fun p=>o62 g u10 p u4
 have u13:=t fun p=>o1026 g u11 p u5 u0
 have u14:=f fun p=>o1196 g p u12 u3 a0
 have u15:=f fun p=>o298 g p u9 u13
 o606 g u15 u2 a1 u14
private lemma r132 (g:Ctx):F g 10 12 13→T g 1 3 6→F g 3 9 11→T g 3 4 15→F g 8 13 14→T g 6 9 14→T g 10 11 14→T g 3 4 11→T g 5 6 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=t fun p=>o1388 g a5 u0 u1 p
 have u7:=f fun p=>o230 g u5 p u4
 have u8:=t fun p=>o1438 g u6 p a0 u2
 have u9:=t fun p=>o233 g u5 u8 p
 have u10:=f fun p=>o557 g a8 p u8
 have u11:=t fun p=>o1122 g a7 p u10 u7
 have u12:=f fun p=>o361 g a1 u11 p
 have u13:=f fun p=>o362 g a1 u11 p
 have u14:=t fun p=>o1398 g a5 u12 p u2
 have u15:=f fun p=>o1379 g u3 p u13 a4
 have u16:=f fun p=>o589 g u9 u14 p
 have u17:=t fun p=>o1231 g a3 a2 u15 p
 o1456 g a6 u17 a0 u16
private lemma r133 (g:Ctx):F g 6 8 10→F g 8 10 14→T g 3 4 15→F g 3 9 11→T g 3 4 14→T g 6 9 12→T g 8 11 12→F g 8 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1382 g a5 p a0 a1
 have u2:=f fun p=>o1349 g u0 p a0 a7
 have u3:=f fun p=>o134 g a3 u2 p
 have u4:=t fun p=>o1201 g a4 a3 u2 p
 have u5:=t fun p=>o1232 g a2 u3 u1 p
 o600 g a6 u4 u5
private lemma r134 (g:Ctx):F g 9 11 14→T g 10 12 13→T g 8 11 14→T g 3 4 14→F g 6 7 10→F g 3 9 11→T g 8 11 12→F g 10 13 14→T g 1 2 6→T g 3 4 15→T g 6 9 12→F g 0 1 2→T g 10 11 15→False:=
 fun a0 a1 a2 a3 _a4 a5 a6 a7 a8 a9 a10 a11 a12=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=f fun p=>o138 g a5 a0 p
 have u9:=t fun p=>o1231 g a9 a5 a0 p
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=t fun p=>o611 g a11 u3 p a5
 have u12:=f fun p=>o583 g u5 p a1
 have u13:=t fun p=>o38 g p u6 a8
 have u14:=f fun p=>o86 g u6 u4 p
 have u15:=f fun p=>o137 g u8 a0 p
 have u16:=t fun p=>o281 g a12 u9 p
 have u17:=f fun p=>o196 g u10 u1 p
 have u18:=t fun p=>o1026 g u11 p u7 u1
 have u19:=f fun p=>o68 g u11 p u14
 have u20:=t fun p=>o619 g a11 u3 p u15
 have u21:=f fun p=>o588 g u5 p u16
 have u22:=t fun p=>o1025 g u11 u6 p u17
 have u23:=f fun p=>o339 g u13 u18 p
 have u24:=t fun p=>o1197 g a3 u19 p a0
 have u25:=t fun p=>r133 g p u21 a9 a5 a3 a10 a6 u12
 have u26:=f fun p=>o345 g a8 p u25
 have u27:=f fun p=>o558 g u22 u25 p
 have u28:=f fun p=>o1435 g a6 p u27 a7
 have u29:=t fun p=>o1201 g a3 a5 p u28
 have u30:=f fun p=>o572 g u24 u29 p
 have u31:=t fun p=>o1316 g u24 u29 u23 p
 have u32:=t fun p=>o1203 g a3 p u30 u2
 have u33:=f fun p=>o592 g u31 a1 p
 have u34:=t fun p=>o1064 g u20 u32 u26 p
 have u35:=t fun p=>o1445 g a2 u9 p u33
 o559 g u22 u34 u35
private lemma r135 (g:Ctx):F g 6 8 10→F g 8 10 12→T g 3 4 15→T g 6 9 12→F g 8 13 14→F g 3 9 11→T g 3 4 14→T g 2 3 6→T g 8 11 12→T g 3 4 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o251 g p a8 a1
 have u2:=f fun p=>o1349 g u0 p a0 a1
 have u3:=t fun p=>o1122 g a9 p a0 u1
 have u4:=f fun p=>o134 g a5 u2 p
 have u5:=t fun p=>o1201 g a6 a5 u2 p
 have u6:=f fun p=>o397 g a7 u3 p
 have u7:=f fun p=>o600 g a8 u5 p
 have u8:=f fun p=>o1383 g a3 p u6 a4
 o1232 g a2 u4 u8 u7
private lemma r136 (g:Ctx):F g 8 10 12→T g 3 4 11→T g 8 11 14→F g 4 9 11→F g 6 7 10→F g 0 1 2→F g 3 9 11→T g 3 4 14→T g 8 11 12→F g 10 13 14→T g 3 4 15→T g 6 9 12→T g 10 11 15→F g 8 13 14→T g 8 9 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=f fun p=>o197 g u0 u1 p
 have u9:=t fun p=>o1438 g a14 a0 p u2
 have u10:=f fun p=>o126 g p u3 a6
 have u11:=t fun p=>o1346 g u3 u0 u1 p
 have u12:=t fun p=>o611 g a5 u4 p a6
 have u13:=f fun p=>o86 g u6 u5 p
 have u14:=t fun p=>o629 g a5 p u6 u5
 have u15:=f fun p=>o196 g u8 u1 p
 have u16:=t fun p=>o609 g a5 u4 p u10
 have u17:=t fun p=>o1026 g u12 p u7 u1
 have u18:=f fun p=>o68 g u12 p u13
 have u19:=f fun p=>o85 g u13 u5 p
 have u20:=t fun p=>o1025 g u12 u6 p u15
 have u21:=t fun p=>r135 g p a0 a10 a11 a13 a6 a7 u16 a8 a1
 have u22:=f fun p=>o339 g u14 u17 p
 have u23:=f fun p=>o395 g u16 p u21
 have u24:=f fun p=>o558 g u20 u21 p
 have u25:=f fun p=>o1431 g u11 p u24 a9
 have u26:=f fun p=>o1435 g a8 p u24 a9
 have u27:=t fun p=>o1197 g a7 u18 p u25
 have u28:=t fun p=>o1231 g a10 a6 u25 p
 have u29:=f fun p=>r134 g u25 u9 a2 a7 a4 a6 a8 a9 p a10 a11 a5 a12
 have u30:=t fun p=>o1201 g a7 a6 p u26
 have u31:=t fun p=>o630 g a5 u29 p u15
 have u32:=f fun p=>o934 g p a5 u29 u19
 have u33:=f fun p=>o572 g u27 u30 p
 have u34:=t fun p=>o1316 g u27 u30 u22 p
 have u35:=f fun p=>o16 g u32 a3 p
 have u36:=f fun p=>o592 g u34 u9 p
 have u37:=t fun p=>o707 g u35 p u33 u2
 have u38:=t fun p=>o1445 g a2 u28 p u36
 have u39:=t fun p=>o1145 g a1 u37 u23 p
 o444 g u31 u39 u38
private lemma r137 (g:Ctx):F g 0 1 2→F g 3 5 6→F g 3 7 8→F g 3 9 11→F g 2 3 4→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=t fun p=>r130 g p a2 a4
 have u10:=t fun p=>r131 g p a4 a3
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=f fun p=>o126 g p u2 a3
 have u13:=f fun p=>o0 g a0 u3 p
 have u14:=t fun p=>o602 g a0 u3 a4 p
 have u15:=t fun p=>o603 g a0 u3 a4 p
 have u16:=t fun p=>o604 g a0 u3 a4 p
 have u17:=t fun p=>o605 g a0 u3 a4 p
 have u18:=t fun p=>o606 g a0 u3 a4 p
 have u19:=t fun p=>o607 g a0 u3 a4 p
 have u20:=t fun p=>o611 g a0 u3 p a3
 have u21:=f fun p=>o200 g u0 u4 p
 have u22:=f fun p=>o229 g u6 p u4
 have u23:=t fun p=>o1389 g u10 u0 u4 p
 have u24:=f fun p=>o196 g u11 u1 p
 have u25:=t fun p=>o609 g a0 u3 p u12
 have u26:=t fun p=>o1103 g u14 p u0 u1
 have u27:=f fun p=>o1113 g u14 p a2 u4
 have u28:=t fun p=>o1157 g u16 a1 u5 p
 have u29:=t fun p=>o1158 g u16 a2 u4 p
 have u30:=t fun p=>o1186 g u17 a2 u4 p
 have u31:=t fun p=>o1227 g u19 a1 u5 p
 have u32:=f fun p=>o203 g u21 u22 p
 have u33:=t fun p=>o1025 g u20 u7 p u24
 have u34:=f fun p=>o394 g u25 u26 p
 have u35:=f fun p=>o601 g u30 p u8
 have u36:=t fun p=>o1392 g u10 u34 u22 p
 have u37:=t fun p=>o1414 g u31 u34 u22 p
 have u38:=t fun p=>o1202 g u18 a3 p u35
 have u39:=t fun p=>o1357 g u2 u38 u0 p
 have u40:=t fun p=>o1358 g u2 u38 u34 p
 have u41:=f fun p=>o591 g u39 p u8
 have u42:=f fun p=>o594 g u40 p u8
 have u43:=t fun p=>r136 g p u15 u23 u27 u34 a0 a3 u18 u29 u42 u19 u28 u37 u41 u9
 have u44:=f fun p=>o583 g u6 u43 p
 have u45:=t fun p=>o1362 g u2 u38 p u44
 have u46:=f fun p=>r132 g u44 p a3 u19 u41 u10 u36 u15 u33
 have u47:=f fun p=>o398 g u25 p u45
 o642 g u13 u46 u47 u32
private lemma r138 (g:Ctx):T g 1 2 5→F g 3 7 8→F g 2 3 4→F g 3 9 11→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1460 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1470 g p
 have u5:=f fun p=>o20 g u2 a2 p
 have u6:=t fun p=>o21 g u2 p a0
 have u7:=t fun p=>o735 g u2 p a1 u0
 have u8:=f fun p=>o353 g u6 p u1
 have u9:=t fun p=>r137 g p u8 a1 a3 a2
 have u10:=f fun p=>o298 g u9 a0 p
 have u11:=f fun p=>r8 g a0 p u5 u9
 have u12:=f fun p=>o65 g u7 p u10
 have u13:=f fun p=>o1260 g p u11 u4 u3
 have u14:=f fun p=>o1102 g p u12 u4 u0
 o720 g u2 a2 u14 u13
private lemma r139 (g:Ctx):F g 9 11 14→T g 4 11 14→F g 3 9 11→T g 3 4 9→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o171 g p a0 a1
 o1195 g a3 u0 a2 a0
private lemma r140 (g:Ctx):T g 4 9 11→F g 6 8 10→F g 3 9 11→T g 3 4 6→F g 2 3 4→F g 8 13 14→F g 2 7 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1047 g p a0 a6 u2
 have u5:=f fun p=>o230 g u3 p u2
 have u6:=f fun p=>o59 g a4 u4 p
 have u7:=t fun p=>o1263 g a0 p a1 u5
 have u8:=t fun p=>o739 g u1 u6 a2 p
 have u9:=f fun p=>o461 g a3 u7 p
 o1379 g u0 u8 u9 a5
private lemma r141 (g:Ctx):T g 9 11 14→F g 10 12 13→T g 3 4 10→F g 1 4 9→F g 0 2 3→F g 8 13 14→T g 2 4 6→F g 6 8 10→T g 3 4 9→F g 3 7 8→F g 10 13 14→T g 5 6 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=t fun p=>o1451 g a0 p a1 u2
 have u5:=f fun p=>o579 g u3 a0 p
 have u6:=t fun p=>o1346 g u3 u0 u1 p
 have u7:=f fun p=>o469 g a8 p u4
 have u8:=t fun p=>o1432 g u6 a0 p u2
 have u9:=f fun p=>o47 g a3 u7 p
 have u10:=t fun p=>o804 g a3 u7 p a10
 have u11:=f fun p=>o559 g a11 p u8
 have u12:=t fun p=>o811 g u9 p a1 u2
 have u13:=f fun p=>r68 g a8 a6 a7 p a4 a5 a3 u5 u10 a9
 o1143 g a2 u12 u13 u11
private lemma r142 (g:Ctx):T g 8 10 12→F g 3 7 8→T g 3 4 10→F g 3 9 11→F g 2 3 4→T g 3 4 6→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=t fun p=>r62 g p
 have u12:=t fun p=>r131 g p a4 a3
 have u13:=f fun p=>r138 g p a1 a4 a3
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=f fun p=>o20 g u5 a4 p
 have u16:=f fun p=>o200 g u0 u6 p
 have u17:=f fun p=>o229 g u8 p u6
 have u18:=f fun p=>o230 g u8 p u6
 have u19:=t fun p=>o233 g u8 a0 p
 have u20:=f fun p=>o446 g p u8 a0
 have u21:=f fun p=>o583 g u8 a0 p
 have u22:=f fun p=>o584 g u8 a0 p
 have u23:=t fun p=>o764 g u13 u9 u7 p
 have u24:=f fun p=>o965 g p u13 u9 u7
 have u25:=f fun p=>o967 g p u13 u9 u7
 have u26:=f fun p=>o196 g u14 u1 p
 have u27:=f fun p=>o203 g u16 u17 p
 have u28:=t fun p=>o232 g u19 a0 p
 have u29:=f fun p=>o1048 g p u4 u20 u6
 have u30:=t fun p=>o1399 g u12 p u21 u3
 have u31:=f fun p=>o282 g u22 u3 p
 have u32:=t fun p=>o1371 g u23 u0 u6 p
 have u33:=t fun p=>o760 g u13 u9 p u26
 have u34:=t fun p=>o767 g u13 u9 p u27
 have u35:=f fun p=>o552 g u2 p u28
 have u36:=f fun p=>o462 g a5 p u30
 have u37:=f fun p=>o601 g u32 p u11
 have u38:=f fun p=>o557 g u33 p a0
 have u39:=f fun p=>o477 g p u34 u30
 have u40:=t fun p=>o1392 g u12 u35 u17 p
 have u41:=t fun p=>o1393 g u12 u35 p u31
 have u42:=t fun p=>o750 g u15 p u36 u27
 have u43:=t fun p=>o794 g u24 a3 p u37
 have u44:=t fun p=>o727 g u5 p u39 u7
 have u45:=t fun p=>o234 g u8 u41 p
 have u46:=f fun p=>o591 g u45 p u11
 have u47:=f fun p=>r140 g p u38 a3 a5 a4 u46 u20
 have u48:=t fun p=>o720 g u5 a4 p u47
 have u49:=t fun p=>o1102 g u48 p u10 u1
 have u50:=t fun p=>o1103 g u48 p u0 u1
 have u51:=f fun p=>o315 g p u44 u49
 have u52:=f fun p=>r141 g p u21 a2 u25 u51 u46 u42 u38 u48 a1 u31 u33
 have u53:=t fun p=>o645 g p u24 a3 u52
 have u54:=t fun p=>o675 g u51 p a3 u52
 have u55:=t fun p=>o795 g u24 a3 u52 p
 have u56:=f fun p=>o308 g u53 p u50
 have u57:=t fun p=>o70 g p u29 u54
 have u58:=t fun p=>o1456 g u40 u55 u21 p
 have u59:=t fun p=>o789 g u56 p u38 u18
 have u60:=f fun p=>o589 g u19 p u58
 have u61:=f fun p=>o396 g u57 u59 p
 o1361 g u4 u43 u61 u60
private lemma r143 (g:Ctx):F g 6 8 10→F g 4 9 11→F g 3 9 11→F g 1 3 9→F g 1 4 9→T g 6 9 12→F g 8 10 14→F g 8 10 12→False:=
 fun a0 _a1 a2 a3 _a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1382 g a5 p a0 a6
 have u4:=f fun p=>o1349 g u1 p a0 a7
 have u5:=t fun p=>o1353 g a5 u0 u2 p
 have u6:=f fun p=>o134 g a2 u4 p
 have u7:=t fun p=>o792 g a3 a2 u4 p
 have u8:=t fun p=>o797 g a3 u6 u3 p
 o600 g u5 u7 u8
private lemma r144 (g:Ctx):F g 9 11 14→F g 8 10 12→F g 3 9 11→F g 2 3 4→F g 3 7 8→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r131 g p a3 a2
 have u12:=t fun p=>r130 g p a4 a3
 have u13:=f fun p=>r138 g p a4 a3 a2
 have u14:=f fun p=>o197 g u0 u1 p
 have u15:=t fun p=>o739 g u4 p a2 a0
 have u16:=f fun p=>o1119 g p u3 a4 u5
 have u17:=f fun p=>o230 g u7 p u5
 have u18:=f fun p=>o86 g u8 u6 p
 have u19:=t fun p=>o1389 g u11 u0 u5 p
 have u20:=t fun p=>o1438 g u12 a1 p u2
 have u21:=t fun p=>o763 g u13 u8 u6 p
 have u22:=t fun p=>o764 g u13 u8 u6 p
 have u23:=f fun p=>o965 g p u13 u8 u6
 have u24:=f fun p=>o967 g p u13 u8 u6
 have u25:=f fun p=>o196 g u14 u1 p
 have u26:=t fun p=>o60 g a3 p u15
 have u27:=t fun p=>o71 g p u16 u15
 have u28:=t fun p=>o67 g p u18 u15
 have u29:=t fun p=>o775 g u13 u18 p a0
 have u30:=t fun p=>o1353 g u21 u0 u5 p
 have u31:=t fun p=>o1371 g u22 u0 u5 p
 have u32:=t fun p=>o795 g u23 a2 a0 p
 have u33:=t fun p=>o760 g u13 u8 p u25
 have u34:=t fun p=>o1102 g u26 p u9 u1
 have u35:=f fun p=>o1113 g u26 p a4 u5
 have u36:=f fun p=>r139 g a0 p a2 u26
 have u37:=f fun p=>o601 g u31 p u10
 have u38:=t fun p=>o1444 g u19 u32 u17 p
 have u39:=f fun p=>o384 g u28 u34 p
 have u40:=f fun p=>o48 g u24 u35 p
 have u41:=t fun p=>o726 g u4 a3 p u36
 have u42:=t fun p=>o794 g u23 a2 p u37
 have u43:=t fun p=>o281 g u38 u32 p
 have u44:=t fun p=>o1328 g u29 u42 u39 p
 have u45:=f fun p=>o588 g u7 p u43
 have u46:=f fun p=>o594 g u44 p u10
 have u47:=t fun p=>r143 g p u35 a2 u23 u24 u21 u45 a1
 have u48:=f fun p=>o395 g u27 p u47
 have u49:=f fun p=>o558 g u33 u47 p
 have u50:=f fun p=>o1435 g u30 p u49 u46
 have u51:=t fun p=>o792 g u23 a2 p u50
 have u52:=f fun p=>o572 g u29 u51 p
 have u53:=t fun p=>o1316 g u29 u51 u39 p
 have u54:=t fun p=>o812 g u40 p u52 u2
 have u55:=f fun p=>o592 g u53 u20 p
 have u56:=t fun p=>o1145 g u41 u54 u48 p
 have u57:=t fun p=>o1445 g u19 u32 p u55
 o559 g u33 u56 u57
private lemma r145 (g:Ctx):F g 7 10 13→T g 2 4 6→F g 2 3 4→T g 5 6 8→T g 6 8 13→T g 9 11 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1470 g p
 have u7:=f fun p=>o476 g p a3 a4
 have u8:=t fun p=>o1319 g a3 a4 p a0
 have u9:=t fun p=>o1358 g u2 a5 p a0
 have u10:=t fun p=>o727 g u3 p u7 u5
 have u11:=f fun p=>o420 g a1 p u9
 have u12:=f fun p=>o384 g u10 p u8
 have u13:=f fun p=>o1262 g p u11 u0 u4
 have u14:=f fun p=>o1102 g p u12 u6 u1
 o720 g u3 a2 u14 u13
private lemma r146 (g:Ctx):F g 3 7 8→F g 2 3 4→F g 3 9 11→T g 3 4 6→T g 3 4 10→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r138 g p a0 a1 a2
 have u10:=f fun p=>r142 g p a0 a4 a2 a1 a3
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=t fun p=>o1346 g u2 u0 u1 p
 have u13:=f fun p=>o20 g u3 a1 p
 have u14:=f fun p=>o230 g u6 p u4
 have u15:=f fun p=>o86 g u7 u5 p
 have u16:=t fun p=>o764 g u9 u7 u5 p
 have u17:=t fun p=>r144 g p u10 a2 a1 a0
 have u18:=f fun p=>o196 g u11 u1 p
 have u19:=f fun p=>o85 g u15 u5 p
 have u20:=f fun p=>o581 g u16 p u8
 have u21:=t fun p=>o760 g u9 u7 p u18
 have u22:=t fun p=>o272 g p u20 u17
 have u23:=t fun p=>o1357 g u2 u22 u0 p
 have u24:=f fun p=>o591 g u23 p u8
 have u25:=t fun p=>o1379 g u2 u17 p u24
 have u26:=f fun p=>o461 g a3 p u25
 have u27:=t fun p=>o749 g u13 p u26 u18
 have u28:=t fun p=>r145 g p u27 a1 u21 u25 u22
 have u29:=f fun p=>o594 g u28 p u8
 have u30:=t fun p=>o1431 g u12 u17 p u29
 have u31:=f fun p=>o558 g u21 p u30
 have u32:=f fun p=>o1273 g p u26 u31 u10
 have u33:=f fun p=>o1349 g u2 p u31 u10
 have u34:=t fun p=>o725 g u3 a1 p u32
 have u35:=t fun p=>o737 g u3 p a2 u33
 have u36:=t fun p=>o1122 g u34 p u31 u14
 have u37:=t fun p=>o70 g p u19 u35
 o397 g u37 u36 u25
private lemma r147 (g:Ctx):F g 2 3 4→F g 3 9 11→F g 4 7 9→F g 4 6 9→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=t fun p=>r131 g p a0 a1
 have u12:=f fun p=>o167 g a2 u1 p
 have u13:=t fun p=>o715 g u5 a0 p a3
 have u14:=f fun p=>o172 g u2 p u7
 have u15:=f fun p=>o230 g u8 p u6
 have u16:=f fun p=>o86 g u9 u7 p
 have u17:=t fun p=>o1388 g u11 u0 u1 p
 have u18:=t fun p=>o1389 g u11 u0 u6 p
 have u19:=t fun p=>o718 g u5 a0 p u12
 have u20:=f fun p=>o89 g u16 u14 p
 have u21:=f fun p=>o468 g u19 p u18
 have u22:=f fun p=>o168 g u21 u15 p
 have u23:=t fun p=>o724 g u5 a0 p u22
 have u24:=t fun p=>r146 g p a0 a1 u13 u23
 have u25:=t fun p=>o116 g p u10 u24
 have u26:=t fun p=>o130 g u24 u8 p
 have u27:=f fun p=>o401 g p u24 u8
 have u28:=f fun p=>o487 g u24 u8 p
 have u29:=t fun p=>o117 g p u10 u25
 have u30:=f fun p=>o72 g u27 u20 p
 have u31:=t fun p=>o1438 g u17 u28 p u3
 have u32:=f fun p=>o66 g p u29 u27
 have u33:=t fun p=>o737 g u5 u30 a1 p
 have u34:=f fun p=>o491 g u26 p u31
 have u35:=t fun p=>o727 g u5 u32 p u7
 have u36:=t fun p=>o1348 g u4 u33 p u34
 o474 g u35 u2 u36
private lemma r148 (g:Ctx):T g 3 7 8→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>r129 g p a1
 have u7:=t fun p=>o121 g p u0 a0
 have u8:=f fun p=>o148 g a1 u3 p
 have u9:=f fun p=>o172 g u1 p u3
 have u10:=f fun p=>o401 g p a0 u4
 have u11:=t fun p=>o116 g p u5 a0
 have u12:=t fun p=>o122 g p u0 u7
 have u13:=f fun p=>o147 g u8 u3 p
 have u14:=f fun p=>o153 g u8 u9 p
 have u15:=t fun p=>o117 g p u5 u11
 have u16:=f fun p=>o69 g p u12 u10
 have u17:=t fun p=>r147 g p u6 u14 u13
 have u18:=f fun p=>o66 g p u15 u10
 have u19:=f fun p=>o57 g u17 p u16
 have u20:=t fun p=>o727 g u2 u18 p u3
 o95 g u19 a1 u20
private lemma r149 (g:Ctx):F g 2 3 5→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>r129 g p a1
 have u5:=f fun p=>o148 g a1 u2 p
 have u6:=f fun p=>o172 g u0 p u2
 have u7:=t fun p=>o727 g u1 a0 p u2
 have u8:=f fun p=>o61 g a0 u3 p
 have u9:=f fun p=>o147 g u5 u2 p
 have u10:=f fun p=>o153 g u5 u6 p
 have u11:=t fun p=>o95 g p a1 u7
 have u12:=t fun p=>r147 g p u4 u10 u9
 o57 g u12 u11 u8
private lemma r150 (g:Ctx):T g 3 5 7→T g 4 6 8→F g 4 5 6→F g 2 3 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=t fun p=>o1462 g p
 have u4:=f fun p=>o1463 g p
 have u5:=t fun p=>o1464 g p
 have u6:=f fun p=>o1465 g p
 have u7:=f fun p=>o1466 g p
 have u8:=f fun p=>o1467 g p
 have u9:=t fun p=>o1468 g p
 have u10:=f fun p=>o1469 g p
 have u11:=t fun p=>r62 g p
 have u12:=t fun p=>r101 g p a0
 have u13:=f fun p=>r129 g p a2
 have u14:=f fun p=>r148 g p a2
 have u15:=t fun p=>r149 g p a2
 have u16:=f fun p=>o523 g a1 p u3
 have u17:=t fun p=>o1346 g u5 u0 u1 p
 have u18:=f fun p=>o25 g u6 a3 p
 have u19:=f fun p=>o200 g u0 u7 p
 have u20:=f fun p=>o148 g a2 u8 p
 have u21:=f fun p=>o172 g u2 p u8
 have u22:=f fun p=>o229 g u9 p u7
 have u23:=f fun p=>o126 g p u5 u13
 have u24:=f fun p=>o1119 g p u5 u14 u7
 have u25:=f fun p=>o63 g u15 p a3
 have u26:=f fun p=>o315 g p u15 a0
 have u27:=f fun p=>o384 g u15 a0 p
 have u28:=f fun p=>o387 g u15 a0 p
 have u29:=t fun p=>o729 g u6 a3 p u16
 have u30:=f fun p=>o147 g u20 u8 p
 have u31:=f fun p=>o153 g u20 u21 p
 have u32:=f fun p=>o203 g u19 u22 p
 have u33:=t fun p=>o609 g p u6 a3 u23
 have u34:=f fun p=>o71 g a3 u24 p
 have u35:=f fun p=>o936 g p u26 a3 u23
 have u36:=t fun p=>r147 g p u13 u31 u30
 have u37:=t fun p=>o670 g u26 a3 p u32
 have u38:=f fun p=>o298 g u33 p u12
 have u39:=t fun p=>o673 g u26 u34 u13 p
 have u40:=t fun p=>o674 g u26 u34 u13 p
 have u41:=t fun p=>o675 g u26 u34 u13 p
 have u42:=t fun p=>o767 g u38 u10 p u32
 have u43:=f fun p=>o575 g u5 u39 p
 have u44:=t fun p=>o1357 g u5 u40 u0 p
 have u45:=t fun p=>o1381 g u5 u41 p u4
 have u46:=t fun p=>o1432 g u17 u41 p u4
 have u47:=f fun p=>o173 g u42 p u27
 have u48:=t fun p=>o663 g u35 p u43 u4
 have u49:=f fun p=>o591 g u44 p u11
 have u50:=f fun p=>o484 g u29 p u46
 have u51:=t fun p=>o1358 g u5 u40 u47 p
 have u52:=t fun p=>o1000 g u48 u6 a3 p
 have u53:=t fun p=>o1379 g u5 u41 p u49
 have u54:=t fun p=>o1006 g u48 u18 p u50
 have u55:=f fun p=>o594 g u51 p u11
 have u56:=t fun p=>o1177 g u52 u45 u25 p
 have u57:=t fun p=>o1276 g a1 u53 p u28
 have u58:=t fun p=>o1380 g u5 u41 p u55
 have u59:=t fun p=>o1431 g u17 u41 p u55
 have u60:=f fun p=>o175 g u56 p u28
 have u61:=t fun p=>o186 g u56 u45 p
 have u62:=f fun p=>o371 g u36 p u57
 have u63:=f fun p=>o443 g u54 p u59
 have u64:=t fun p=>o1376 g u5 u41 u60 p
 have u65:=t fun p=>o1349 g u5 u39 u63 p
 have u66:=f fun p=>o545 g p u64 u11
 have u67:=f fun p=>o583 g u9 u65 p
 have u68:=t fun p=>o1088 g u54 u53 p u66
 have u69:=t fun p=>o221 g p u67 u58
 have u70:=f fun p=>o295 g u33 p u68
 have u71:=t fun p=>o1146 g u37 u69 u62 p
 have u72:=t fun p=>o748 g u70 p a2 u8
 o418 g u72 u71 u61
private lemma r151 (g:Ctx):T g 6 10 12→T g 0 1 2→F g 4 7 8→T g 7 12 13→T g 3 6 10→F g 3 4 7→F g 3 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1470 g p
 have u2:=t fun p=>o1147 g a4 a0 a5 p
 have u3:=t fun p=>o1148 g a4 a0 a6 p
 have u4:=f fun p=>o429 g p u2 a3
 have u5:=f fun p=>o513 g p u3 a3
 have u6:=t fun p=>o752 g p u4 a2 u0
 have u7:=t fun p=>o823 g p u5 u1 u0
 o294 g a1 u6 u7
private lemma r152 (g:Ctx):F g 2 3 6→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>o54 g a0 a1 p
 have u11:=f fun p=>r129 g p a2
 have u12:=f fun p=>r148 g p a2
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o856 g a1 p u0 u1
 have u15:=t fun p=>o1346 g u3 u0 u1 p
 have u16:=f fun p=>o25 g u4 a0 p
 have u17:=f fun p=>o200 g u0 u5 p
 have u18:=f fun p=>o148 g a2 u6 p
 have u19:=f fun p=>o229 g u7 p u5
 have u20:=f fun p=>o126 g p u3 u11
 have u21:=t fun p=>o735 g u4 p u12 u1
 have u22:=f fun p=>o1119 g p u3 u12 u5
 have u23:=f fun p=>o196 g u13 u1 p
 have u24:=t fun p=>o202 g u17 p u3
 have u25:=f fun p=>o147 g u18 u6 p
 have u26:=f fun p=>o203 g u17 u19 p
 have u27:=t fun p=>o609 g p u4 a0 u20
 have u28:=f fun p=>o974 g p u4 a0 u20
 have u29:=f fun p=>o71 g a0 u22 p
 have u30:=t fun p=>o729 g u4 a0 p u23
 have u31:=t fun p=>o715 g u4 p a1 u25
 have u32:=t fun p=>o732 g u4 a0 p u26
 have u33:=t fun p=>o737 g u4 u29 u11 p
 have u34:=t fun p=>o738 g u4 u29 u11 p
 have u35:=t fun p=>o739 g u4 u29 u11 p
 have u36:=f fun p=>o575 g u3 u33 p
 have u37:=t fun p=>o1347 g u3 u33 u0 p
 have u38:=t fun p=>o1357 g u3 u34 u0 p
 have u39:=t fun p=>o1425 g u24 u35 p u2
 have u40:=t fun p=>o1432 g u15 u35 p u2
 have u41:=t fun p=>o781 g u28 p u36 u2
 have u42:=f fun p=>o591 g u38 p u9
 have u43:=f fun p=>o484 g u30 p u40
 have u44:=f fun p=>o538 g p u37 u40
 have u45:=t fun p=>o1379 g u3 u35 p u42
 have u46:=t fun p=>o1073 g u41 u10 p u43
 have u47:=t fun p=>o125 g u30 u45 p
 have u48:=t fun p=>o1172 g u30 u45 a1 p
 have u49:=f fun p=>r150 g p u46 a2 a0
 have u50:=t fun p=>o1173 g u30 u45 u49 p
 have u51:=f fun p=>o568 g u50 p u9
 have u52:=t fun p=>o1376 g u3 u35 p u51
 have u53:=t fun p=>o124 g u47 u52 p
 have u54:=t fun p=>o158 g u48 u52 p
 have u55:=f fun p=>o318 g p u21 u53
 have u56:=f fun p=>o380 g u31 p u54
 have u57:=f fun p=>o936 g p u55 a0 u20
 have u58:=t fun p=>o688 g p u56 u44 u1
 have u59:=f fun p=>r151 g p u27 u44 u39 u32 u56 u49
 have u60:=t fun p=>o663 g u57 p u36 u2
 have u61:=t fun p=>o1362 g u3 u34 u59 p
 have u62:=t fun p=>o1006 g u60 u16 p u43
 have u63:=f fun p=>o583 g u7 p u61
 have u64:=t fun p=>o1349 g u3 u33 p u63
 have u65:=f fun p=>o443 g u62 u64 p
 have u66:=t fun p=>o1107 g u30 u64 u49 p
 have u67:=t fun p=>o1431 g u15 u35 u65 p
 have u68:=f fun p=>o551 g p u67 u9
 have u69:=f fun p=>o573 g p u67 u9
 have u70:=t fun p=>o1077 g u21 u53 p u68
 have u71:=t fun p=>o1275 g u14 u52 p u69
 have u72:=f fun p=>o297 g u27 p u70
 have u73:=f fun p=>o328 g u58 p u71
 have u74:=t fun p=>o748 g u72 p a2 u6
 have u75:=t fun p=>o849 g u73 p u8 u1
 o409 g u74 u75 u66
private lemma r153 (g:Ctx):T g 9 11 14→T g 5 6 10→F g 1 2 4→T g 2 4 5→T g 4 6 7→T g 2 3 4→F g 8 10 13→F g 9 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>r62 g p
 have u5:=t fun p=>o272 g p a7 a0
 have u6:=f fun p=>o197 g u0 u1 p
 have u7:=t fun p=>o1346 g u2 u0 u1 p
 have u8:=t fun p=>o1357 g u2 u5 u0 p
 have u9:=f fun p=>o196 g u6 u1 p
 have u10:=t fun p=>o1431 g u7 a0 a6 p
 have u11:=f fun p=>o591 g u8 p u4
 have u12:=f fun p=>o573 g p u10 u4
 have u13:=f fun p=>o594 g p u10 u4
 have u14:=t fun p=>o1379 g u2 a0 p u11
 have u15:=t fun p=>o1358 g u2 u5 p u13
 have u16:=t fun p=>o173 g a1 u15 p
 have u17:=f fun p=>o420 g p a4 u15
 have u18:=f fun p=>o409 g a3 p u16
 have u19:=t fun p=>o749 g a2 u17 p u9
 have u20:=t fun p=>o849 g p u18 u3 u1
 have u21:=t fun p=>o1277 g u19 u14 p u12
 o373 g a5 u20 u21
private lemma r154 (g:Ctx):F g 4 9 11→T g 9 11 12→T g 5 6 8→T g 10 12 13→F g 3 4 6→T g 8 11 14→T g 6 8 10→F g 9 11 14→F g 1 2 4→F g 3 4 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=t fun p=>o758 g a8 p a0 a7
 have u4:=t fun p=>o865 g a9 a0 a7 p
 have u5:=t fun p=>o856 g a4 p u0 u1
 have u6:=f fun p=>o445 g p u2 a1
 have u7:=f fun p=>o577 g u2 a1 p
 have u8:=t fun p=>o1347 g u2 a1 u0 p
 have u9:=t fun p=>o79 g p u6 u3
 have u10:=t fun p=>o288 g u7 p u4
 have u11:=f fun p=>o420 g u9 u5 p
 have u12:=f fun p=>o422 g u9 p a6
 have u13:=f fun p=>o590 g u8 p u10
 have u14:=t fun p=>o1348 g u2 a1 u11 p
 have u15:=t fun p=>o861 g a4 u12 p u13
 have u16:=f fun p=>o592 g u14 a3 p
 have u17:=f fun p=>o559 g a2 u15 p
 o1445 g a5 u4 u17 u16
private lemma r155 (g:Ctx):F g 11 14 15→F g 2 4 9→F g 1 2 4→F g 3 9 11→F g 9 11 14→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1466 g p
 have u1:=f fun p=>o1467 g p
 have u2:=f fun p=>o1469 g p
 have u3:=f fun p=>o1470 g p
 have u4:=t fun p=>o698 g p a3 a4 a0
 have u5:=t fun p=>o758 g a2 a1 p a4
 have u6:=t fun p=>o795 g p a3 a4 a0
 have u7:=t fun p=>o929 g u4 p a2 a1
 have u8:=t fun p=>o1260 g u5 p u3 u0
 have u9:=t fun p=>o965 g u6 p u2 u1
 r8 g u9 u8 a2 u7
private lemma r156 (g:Ctx):T g 9 11 12→T g 5 6 8→F g 1 2 4→F g 4 6 9→F g 3 4 6→F g 3 9 11→T g 8 11 14→T g 10 12 13→T g 2 4 5→T g 2 3 4→F g 9 13 14→T g 2 3 6→F g 3 5 11→F g 8 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>o104 g a4 a3 p
 have u7:=t fun p=>o856 g a4 p u0 u1
 have u8:=f fun p=>o575 g u3 a0 p
 have u9:=f fun p=>o577 g u3 a0 p
 have u10:=t fun p=>o1349 g u3 a0 p a13
 have u11:=t fun p=>o877 g a12 p u8 u2
 have u12:=t fun p=>o177 g a1 u10 p
 have u13:=f fun p=>o395 g a11 p u10
 have u14:=f fun p=>o558 g a1 u10 p
 have u15:=f fun p=>o416 g a8 p u11
 have u16:=t fun p=>o176 g u12 u10 p
 have u17:=f fun p=>r153 g p u12 a2 a8 u7 a9 u14 a10
 have u18:=f fun p=>o412 g a8 p u16
 have u19:=t fun p=>r154 g p a0 a1 a7 a4 a6 u10 u17 a2 u6
 have u20:=t fun p=>o155 g u15 p u19
 have u21:=f fun p=>o432 g p u19 a0
 have u22:=t fun p=>o1260 g u19 p u5 u4
 have u23:=t fun p=>o1268 g u19 a0 u18 p
 have u24:=t fun p=>r155 g p u21 a2 a5 u17
 have u25:=f fun p=>o320 g p a8 u22
 have u26:=f fun p=>o409 g a8 u22 p
 have u27:=t fun p=>o288 g u9 p u24
 have u28:=t fun p=>o1316 g u20 a0 u26 p
 have u29:=f fun p=>o571 g u23 p u27
 have u30:=f fun p=>o592 g u28 a7 p
 have u31:=t fun p=>o1445 g a6 u24 p u30
 have u32:=f fun p=>o559 g a1 p u31
 have u33:=t fun p=>o790 g p u13 u32 u29
 have u34:=t fun p=>o861 g a4 p u32 u29
 have u35:=f fun p=>o422 g p u34 u10
 have u36:=f fun p=>o911 g p u33 u25 u35
 have u37:=f fun p=>o964 g p a2 u35 a3
 o645 g u36 u37 a5 u17
private lemma r157 (g:Ctx):F g 1 3 9→F g 9 12 14→T g 8 11 12→F g 3 9 11→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o134 g a3 a4 p
 have u1:=t fun p=>o792 g a0 a3 a4 p
 have u2:=t fun p=>o797 g a0 u0 a1 p
 o600 g a2 u1 u2
private lemma r158 (g:Ctx):F g 0 3 9→F g 9 12 14→T g 8 11 12→F g 3 9 11→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o134 g a3 a4 p
 have u1:=t fun p=>o695 g a0 a3 a4 p
 have u2:=t fun p=>o699 g a0 u0 a1 p
 o600 g a2 u1 u2
private lemma r159 (g:Ctx):F g 9 12 14→F g 9 11 12→T g 8 11 12→F g 3 4 9→F g 1 2 4→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r157 g p a0 a2 a5 a1
 have u8:=t fun p=>r158 g p a0 a2 a5 a1
 have u9:=t fun p=>o737 g u1 p a5 a1
 have u10:=t fun p=>o965 g u7 p u5 u3
 have u11:=t fun p=>o966 g u7 p u6 u0
 have u12:=t fun p=>o1026 g u9 p u6 u0
 have u13:=t fun p=>o39 g u10 u11 p
 have u14:=f fun p=>o298 g p u10 u12
 have u15:=f fun p=>o348 g u13 p u4
 have u16:=t fun p=>o929 g u8 u14 a4 p
 have u17:=f fun p=>o1047 g u16 p u15 u2
 have u18:=f fun p=>o170 g u17 a1 p
 have u19:=t fun p=>o862 g a3 u17 a1 p
 have u20:=t fun p=>o867 g a3 u18 a0 p
 o600 g a2 u19 u20
private lemma r160 (g:Ctx):F g 4 9 11→T g 2 4 6→T g 9 12 14→F g 3 4 9→F g 3 4 6→T g 5 6 8→T g 8 9 12→F g 11 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>o597 g a6 a2 p
 have u10:=t fun p=>o864 g a3 a0 p a7
 have u11:=t fun p=>o856 g a4 p u0 u1
 have u12:=t fun p=>o720 g u3 p a3 a0
 have u13:=f fun p=>o230 g u6 p u4
 have u14:=t fun p=>o1357 g u2 u10 u0 p
 have u15:=f fun p=>o321 g p a1 u11
 have u16:=f fun p=>o420 g a1 u11 p
 have u17:=f fun p=>o591 g u14 p u8
 have u18:=f fun p=>o9 g p u12 u15
 have u19:=t fun p=>o1358 g u2 u10 u16 p
 have u20:=f fun p=>o594 g u19 p u8
 have u21:=t fun p=>o1433 g a6 a2 p u20
 have u22:=f fun p=>o558 g a5 p u21
 have u23:=t fun p=>o858 g a4 p u22 u13
 have u24:=f fun p=>o424 g a1 u23 p
 have u25:=f fun p=>o1379 g u2 p u24 u17
 have u26:=f fun p=>o1383 g p a2 u24 u17
 have u27:=f fun p=>o1223 g p a3 a0 u25
 have u28:=f fun p=>o1069 g p u7 u5 u26
 o681 g u18 u28 u27 u9
private lemma r161 (g:Ctx):T g 1 3 9→T g 5 6 8→F g 3 4 6→T g 8 9 12→T g 9 12 14→T g 9 12 13→F g 4 5 6→F g 1 2 4→F g 11 13 14→T g 2 5 7→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1469 g p
 have u5:=t fun p=>r62 g p
 have u6:=t fun p=>o250 g a3 a5 p
 have u7:=f fun p=>r148 g p a6
 have u8:=f fun p=>o148 g a6 u2 p
 have u9:=t fun p=>o748 g a7 p a6 u2
 have u10:=f fun p=>o230 g u3 p u1
 have u11:=t fun p=>o965 g a0 p u4 u2
 have u12:=f fun p=>o598 g u6 p u5
 have u13:=f fun p=>o1119 g p u0 u7 u1
 have u14:=f fun p=>o147 g u8 u2 p
 have u15:=t fun p=>o74 g u9 a9 p
 have u16:=t fun p=>o40 g u11 a9 p
 have u17:=f fun p=>o298 g p u11 a9
 have u18:=f fun p=>o339 g u11 a9 p
 have u19:=t fun p=>o831 g u4 u2 p u12
 have u20:=f fun p=>o103 g a2 u13 p
 have u21:=t fun p=>o964 g a0 a7 p u14
 have u22:=f fun p=>o428 g u15 p u3
 have u23:=f fun p=>o348 g u16 p u3
 have u24:=t fun p=>o218 g u19 a5 p
 have u25:=t fun p=>r160 g p u21 a4 u20 a2 a1 a3 a8
 have u26:=f fun p=>o426 g u21 p u24
 have u27:=f fun p=>o1047 g p u25 u23 u1
 have u28:=f fun p=>o152 g a6 u26 p
 have u29:=t fun p=>o628 g u17 a7 u27 p
 have u30:=t fun p=>o156 g u28 p u29
 have u31:=t fun p=>o166 g u26 p u29
 have u32:=t fun p=>o1289 g u29 a5 u22 p
 have u33:=t fun p=>o1330 g u30 a5 u18 p
 have u34:=f fun p=>o591 g u32 p u5
 have u35:=f fun p=>o594 g u33 p u5
 have u36:=t fun p=>o1383 g u31 a4 p u34
 have u37:=t fun p=>o1433 g a3 a4 p u35
 have u38:=f fun p=>o424 g u21 p u36
 have u39:=f fun p=>o558 g a1 p u37
 o858 g a2 u38 u39 u10
private lemma r162 (g:Ctx):T g 4 5 7→T g 0 1 3→T g 6 8 13→F g 3 6 8→F g 3 4 6→T g 5 6 8→T g 8 9 12→T g 9 12 14→T g 9 11 13→T g 5 9 11→T g 2 4 5→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 _a8 _a9 a10=>
 have u0:=f fun p=>o1466 g p
 have u1:=t fun p=>o1468 g p
 have u2:=t fun p=>r62 g p
 have u3:=f fun p=>o320 g p a10 a0
 have u4:=f fun p=>o409 g a10 a0 p
 have u5:=f fun p=>o230 g u1 p u0
 have u6:=t fun p=>o1319 g a5 a2 u4 p
 have u7:=f fun p=>o594 g u6 p u2
 have u8:=t fun p=>o1433 g a6 a7 p u7
 have u9:=f fun p=>o558 g a5 p u8
 have u10:=t fun p=>o789 g p a3 u9 u5
 have u11:=t fun p=>o858 g a4 p u9 u5
 have u12:=t fun p=>o911 g a1 u10 u3 p
 o424 g u12 u11 a2
private lemma r163 (g:Ctx):T g 5 6 8→T g 10 12 13→T g 8 9 12→F g 11 13 14→F g 4 5 6→F g 1 2 4→F g 9 13 14→T g 8 11 12→T g 8 11 14→F g 3 4 6→F g 8 10 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=f fun p=>o1469 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r129 g p a4
 have u10:=f fun p=>r148 g p a4
 have u11:=f fun p=>o95 g a9 a4 p
 have u12:=t fun p=>r152 g p a9 a4
 have u13:=f fun p=>o148 g a4 u5 p
 have u14:=t fun p=>o748 g a5 p a4 u5
 have u15:=f fun p=>o86 g u6 u5 p
 have u16:=f fun p=>o126 g p u2 u9
 have u17:=f fun p=>o1119 g p u2 u10 u4
 have u18:=t fun p=>o56 g p a9 u12
 have u19:=f fun p=>o147 g u13 u5 p
 have u20:=f fun p=>o114 g u11 u16 p
 have u21:=f fun p=>o103 g a9 u17 p
 have u22:=f fun p=>r156 g p a0 a5 u19 a9 u9 a8 a1 u14 u18 a6 u12 u20 a10
 have u23:=t fun p=>o737 g u3 p u9 u22
 have u24:=t fun p=>r159 g p u22 a7 u21 a5 u9
 have u25:=t fun p=>o1026 g u23 p u7 u1
 have u26:=t fun p=>o275 g p a6 u24
 have u27:=f fun p=>r161 g p a0 a9 a2 u24 u26 a4 a5 a3 u25
 have u28:=t fun p=>o644 g p u27 u9 u22
 have u29:=t fun p=>o794 g u27 u9 p a3
 have u30:=t fun p=>o0 g p u3 u28
 have u31:=t fun p=>o1357 g u2 u29 u0 p
 have u32:=f fun p=>o298 g u30 p u25
 have u33:=f fun p=>o591 g u31 p u8
 have u34:=t fun p=>o763 g u32 u6 u5 p
 have u35:=t fun p=>o774 g u32 u15 p u22
 have u36:=t fun p=>o1383 g u34 u24 p u33
 have u37:=f fun p=>o397 g u12 p u36
 have u38:=f fun p=>r162 g p u28 u36 u37 a9 a0 a2 u24 u29 u35 u14
 have u39:=t fun p=>o849 g p u38 u7 u1
 have u40:=f fun p=>o1260 g p u38 u7 u4
 have u41:=f fun p=>o304 g u28 p u39
 o785 g u41 u21 u40 u22
private lemma r164 (g:Ctx):F g 5 6 8→F g 1 2 4→F g 9 13 14→F g 3 4 6→F g 6 10 12→F g 11 13 14→F g 4 5 6→False:=
 fun a0 a1 _a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o145 g a6 a0 p
 have u7:=f fun p=>r129 g p a6
 have u8:=f fun p=>o197 g u0 u1 p
 have u9:=t fun p=>o856 g a3 p u0 u1
 have u10:=f fun p=>o200 g u0 u4 p
 have u11:=f fun p=>o144 g u6 a0 p
 have u12:=f fun p=>o196 g u8 u1 p
 have u13:=f fun p=>o199 g u10 u4 p
 have u14:=t fun p=>o749 g a1 p u11 u12
 have u15:=t fun p=>o760 g p u5 a0 u12
 have u16:=f fun p=>o1025 g p u5 a0 u12
 have u17:=f fun p=>o1051 g p u5 a0 u13
 have u18:=f fun p=>o420 g u14 u9 p
 have u19:=t fun p=>o611 g p u3 u16 u7
 have u20:=t fun p=>o737 g u3 u16 u7 p
 have u21:=t fun p=>o738 g u3 u16 u7 p
 have u22:=t fun p=>o745 g u3 u17 p a5
 have u23:=f fun p=>o298 g u19 u15 p
 have u24:=f fun p=>o575 g u2 u20 p
 have u25:=t fun p=>o1348 g u2 u20 u18 p
 have u26:=t fun p=>o1362 g u2 u21 a4 p
 have u27:=t fun p=>o141 g p u24 u22
 have u28:=f fun p=>o566 g p u25 u26
 have u29:=t fun p=>o1166 g u27 a3 p a4
 o1032 g u14 u29 u23 u28
private lemma r165 (g:Ctx):T g 10 12 13→F g 1 2 4→F g 11 13 14→F g 4 5 6→T g 8 9 12→F g 9 13 14→T g 8 11 12→T g 8 11 14→F g 3 4 6→T g 5 6 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1468 g p
 have u1:=t fun p=>r163 g a9 a0 a4 a2 a3 a1 a5 a6 a7 a8 p
 o583 g u0 u1 a0
private lemma r166 (g:Ctx):F g 10 12 13→F g 6 10 12→F g 4 5 6→F g 11 13 14→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>r129 g p a2
 have u7:=f fun p=>o1399 g p a1 a0 u0
 have u8:=f fun p=>o1362 g u1 p a1 a0
 have u9:=t fun p=>o846 g p a2 u3 u7
 have u10:=t fun p=>r131 g u7 p u6
 have u11:=f fun p=>o371 g u10 u9 p
 have u12:=f fun p=>o1020 g u10 p u4 u3
 have u13:=f fun p=>o1260 g p u11 u5 u2
 o864 g u12 u13 u8 a3
private lemma r167 (g:Ctx):F g 4 5 7→F g 2 4 6→F g 8 10 12→F g 3 4 9→F g 3 9 11→F g 11 13 14→T g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r62 g p
 have u7:=f fun p=>o197 g u0 u1 p
 have u8:=t fun p=>o799 g p a0 u5 u1
 have u9:=t fun p=>o823 g p a0 u5 u1
 have u10:=f fun p=>o1253 g p a0 u5 u1
 have u11:=f fun p=>o1260 g p a0 u5 u4
 have u12:=f fun p=>o196 g u7 u1 p
 have u13:=t fun p=>o33 g a6 u8 p
 have u14:=f fun p=>o294 g p a6 u9
 have u15:=f fun p=>o80 g a1 u10 p
 have u16:=t fun p=>o864 g a3 u11 p a5
 have u17:=t fun p=>o611 g u14 u3 p a4
 have u18:=t fun p=>o1357 g u2 u16 u0 p
 have u19:=t fun p=>o1023 g u17 a1 p u12
 have u20:=t fun p=>o1026 g u17 p u5 u1
 have u21:=f fun p=>o591 g u18 p u6
 have u22:=f fun p=>o339 g u13 u20 p
 have u23:=f fun p=>o341 g u13 u20 p
 have u24:=f fun p=>o1254 g u19 p a0 u22
 have u25:=f fun p=>o1276 g u19 p a0 u23
 have u26:=f fun p=>o1349 g u2 p u24 a2
 have u27:=f fun p=>o1379 g u2 p u25 u21
 have u28:=f fun p=>o1067 g p u15 u11 u26
 have u29:=f fun p=>o1223 g p a3 u11 u27
 o622 g u14 u3 u28 u29
private lemma r168 (g:Ctx):T g 5 6 8→T g 10 12 13→F g 11 13 14→T g 8 9 12→F g 9 13 14→T g 8 11 12→T g 8 11 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r129 g p a8
 have u10:=f fun p=>r148 g p a8
 have u11:=t fun p=>r152 g p a7 a8
 have u12:=t fun p=>r165 g a1 p a2 a8 a3 a4 a5 a6 a7 a0
 have u13:=t fun p=>o856 g a7 p u0 u1
 have u14:=t fun p=>o1346 g u3 u0 u1 p
 have u15:=f fun p=>o583 g u7 p a1
 have u16:=f fun p=>o1119 g p u3 u10 u5
 have u17:=f fun p=>o337 g u12 p u13
 have u18:=f fun p=>o103 g a7 u16 p
 have u19:=t fun p=>r167 g p u17 u15 u18 u9 a2 u12
 have u20:=f fun p=>o336 g u12 p u19
 have u21:=f fun p=>o1022 g p u20 a8 u6
 have u22:=t fun p=>o611 g p u4 u21 u9
 have u23:=t fun p=>o737 g u4 u21 u9 p
 have u24:=t fun p=>o738 g u4 u21 u9 p
 have u25:=t fun p=>o739 g u4 u21 u9 p
 have u26:=f fun p=>o297 g u22 u12 p
 have u27:=f fun p=>o575 g u3 u23 p
 have u28:=t fun p=>o1349 g u3 u23 p u15
 have u29:=t fun p=>o1357 g u3 u24 u0 p
 have u30:=t fun p=>o1432 g u14 u25 p u2
 have u31:=f fun p=>o558 g a0 u28 p
 have u32:=f fun p=>o591 g u29 p u8
 have u33:=f fun p=>o559 g a0 p u30
 have u34:=t fun p=>o1431 g u14 u25 u31 p
 have u35:=t fun p=>o1379 g u3 u25 p u32
 have u36:=f fun p=>o551 g p u34 u8
 have u37:=f fun p=>o594 g p u34 u8
 have u38:=f fun p=>o1089 g p u35 u26 u36
 have u39:=t fun p=>o1319 g a0 u35 p u37
 have u40:=f fun p=>o331 g p u19 u39
 have u41:=f fun p=>o910 g u22 p u40 a8
 have u42:=f fun p=>o914 g p u11 u40 a8
 have u43:=f fun p=>o1006 g p u41 u38 u33
 have u44:=f fun p=>o937 g p u42 u21 u9
 o663 g u44 u43 u27 u2
private lemma r169 (g:Ctx):F g 6 10 12→F g 9 13 14→F g 3 4 6→F g 11 13 14→F g 4 5 6→T g 8 9 12→T g 8 11 12→T g 8 11 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>r129 g p a4
 have u5:=t fun p=>r166 g p a0 a4 a3
 have u6:=f fun p=>o197 g u0 u1 p
 have u7:=f fun p=>r168 g p u5 a3 a5 a1 a6 a7 a2 a4
 have u8:=f fun p=>o196 g u6 u1 p
 have u9:=t fun p=>r164 g u7 p a1 a2 a0 a3 a4
 have u10:=t fun p=>o818 g p a4 u7 u8
 have u11:=f fun p=>o1025 g p u3 u7 u8
 have u12:=f fun p=>o294 g p u9 u10
 o611 g u12 u2 u11 u4
private lemma r170 (g:Ctx):F g 5 6 8→T g 1 2 4→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>r129 g p a2
 have u5:=f fun p=>o197 g u0 u1 p
 have u6:=f fun p=>o196 g u5 u1 p
 have u7:=t fun p=>o818 g p a2 a0 u6
 have u8:=f fun p=>o1025 g p u3 a0 u6
 have u9:=f fun p=>o294 g p a1 u7
 o611 g u9 u2 u8 u4
private lemma r171 (g:Ctx):T g 2 4 5→F g 2 4 6→F g 3 4 9→T g 6 10 12→T g 4 6 8→F g 11 13 14→F g 3 9 11→T g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>o34 g a7 a0 p
 have u9:=f fun p=>o294 g p a7 a0
 have u10:=f fun p=>o336 g a7 a0 p
 have u11:=f fun p=>o200 g u0 u4 p
 have u12:=f fun p=>o229 g u5 p u4
 have u13:=t fun p=>o611 g u9 u3 p a6
 have u14:=f fun p=>o1260 g p u10 u6 u4
 have u15:=f fun p=>o203 g u11 u12 p
 have u16:=t fun p=>o1026 g u13 p u6 u1
 have u17:=t fun p=>o864 g a2 u14 p a5
 have u18:=f fun p=>o340 g u8 u16 p
 have u19:=f fun p=>o341 g u8 u16 p
 have u20:=t fun p=>o1357 g u2 u17 u0 p
 have u21:=f fun p=>o1265 g p a3 u10 u18
 have u22:=f fun p=>o1276 g a4 p u10 u19
 have u23:=f fun p=>o591 g u20 p u7
 have u24:=f fun p=>o1049 g p a1 u21 u15
 have u25:=f fun p=>o1379 g u2 p u22 u23
 have u26:=t fun p=>o619 g u9 u3 u24 p
 o1220 g u26 a2 u14 u25
private lemma r172 (g:Ctx):T g 1 2 4→F g 3 5 7→F g 4 5 6→F g 3 4 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>r129 g p a2
 have u11:=t fun p=>r170 g p a0 a2
 have u12:=t fun p=>o856 g a3 p u0 u1
 have u13:=t fun p=>o1346 g u3 u0 u1 p
 have u14:=f fun p=>o200 g u0 u5 p
 have u15:=f fun p=>o230 g u7 p u5
 have u16:=t fun p=>o869 g a1 u8 u1 p
 have u17:=t fun p=>o870 g a1 u8 u1 p
 have u18:=t fun p=>o871 g a1 u8 u1 p
 have u19:=t fun p=>o872 g a1 u8 u5 p
 have u20:=t fun p=>o873 g a1 u8 u5 p
 have u21:=t fun p=>o874 g a1 u8 u5 p
 have u22:=f fun p=>o1102 g p a1 u8 u1
 have u23:=f fun p=>o337 g a0 p u12
 have u24:=t fun p=>o202 g u14 p u3
 have u25:=f fun p=>o245 g u13 p u15
 have u26:=f fun p=>o598 g u17 p u9
 have u27:=f fun p=>o601 g u20 p u9
 have u28:=f fun p=>r168 g u11 p u27 u16 u26 u19 u21 a3 a2
 have u29:=t fun p=>r169 g p u26 a3 u27 a2 u16 u19 u21
 have u30:=t fun p=>o1438 g u18 p u28 u2
 have u31:=f fun p=>o557 g u11 p u30
 have u32:=t fun p=>o824 g u23 p u31 u15
 have u33:=f fun p=>r171 g p u23 u22 u29 u32 u27 u10 a0
 have u34:=t fun p=>o823 g u33 p u8 u1
 have u35:=f fun p=>o1022 g p u33 a2 u6
 have u36:=t fun p=>o736 g u4 u35 p u25
 have u37:=t fun p=>o739 g u4 u35 u10 p
 have u38:=t fun p=>o1425 g u24 u37 p u2
 have u39:=t fun p=>o1451 g u37 p u28 u2
 have u40:=f fun p=>o513 g u34 p u38
 o1149 g u36 u39 a1 u40
private lemma r173 (g:Ctx):F g 2 3 9→T g 5 6 8→F g 3 5 7→T g 2 3 6→F g 10 12 13→F g 3 9 11→False:=
 fun a0 a1 _a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=t fun p=>o1468 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>o1346 g u3 u0 u1 p
 have u9:=t fun p=>o738 g u4 a0 a5 p
 have u10:=t fun p=>o739 g u4 a0 a5 p
 have u11:=f fun p=>o230 g u6 p u5
 have u12:=t fun p=>o1357 g u3 u9 u0 p
 have u13:=t fun p=>o1432 g u8 u10 p u2
 have u14:=t fun p=>o1451 g u10 p a4 u2
 have u15:=f fun p=>o245 g u8 p u11
 have u16:=f fun p=>o591 g u12 p u7
 have u17:=f fun p=>o559 g a1 p u13
 have u18:=t fun p=>o736 g u4 a0 p u15
 have u19:=t fun p=>o1379 g u3 u10 p u16
 have u20:=t fun p=>o1150 g u18 u14 p u17
 o397 g a3 u20 u19
private lemma r174 (g:Ctx):T g 9 11 14→F g 6 8 10→T g 6 10 12→F g 1 2 4→F g 4 6 9→T g 2 4 5→T g 4 6 8→T g 2 3 6→T g 2 3 9→F g 8 13 14→F g 10 12 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>o1451 g a0 p a10 u2
 have u8:=t fun p=>o1346 g u3 u0 u1 p
 have u9:=t fun p=>o1377 g u3 a0 a1 p
 have u10:=t fun p=>o1379 g u3 a0 p a9
 have u11:=f fun p=>o200 g u0 u4 p
 have u12:=f fun p=>o229 g u5 p u4
 have u13:=f fun p=>o230 g u5 p u4
 have u14:=t fun p=>o1026 g a8 p u6 u1
 have u15:=f fun p=>o403 g a8 p u7
 have u16:=t fun p=>o1423 g u5 u9 p u2
 have u17:=f fun p=>o397 g a7 p u10
 have u18:=f fun p=>o424 g p a6 u10
 have u19:=f fun p=>o203 g u11 u12 p
 have u20:=f fun p=>o245 g u8 p u13
 have u21:=f fun p=>o436 g u14 p u16
 have u22:=t fun p=>o789 g p u17 a1 u13
 have u23:=f fun p=>o964 g p a3 u18 a4
 have u24:=t fun p=>o750 g a3 u18 p u19
 have u25:=t fun p=>o643 g p u23 u15 u20
 have u26:=t fun p=>o1265 g u24 a2 p u21
 have u27:=t fun p=>o911 g u25 u22 p u18
 o320 g u27 a5 u26
private lemma r175 (g:Ctx):F g 2 4 6→F g 0 2 4→F g 6 8 10→T g 7 8 12→T g 2 3 6→F g 10 12 13→T g 10 11 14→F g 3 9 11→F g 9 11 14→F g 11 13 14→F g 1 2 4→F g 4 6 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=t fun p=>o1464 g p
 have u1:=f fun p=>o1466 g p
 have u2:=t fun p=>o1468 g p
 have u3:=f fun p=>o80 g a0 a11 p
 have u4:=f fun p=>o931 g p a1 a0 a11
 have u5:=f fun p=>o964 g p a10 a0 a11
 have u6:=f fun p=>o230 g u2 p u1
 have u7:=t fun p=>r155 g p u3 a10 a7 a8
 have u8:=t fun p=>o697 g u4 a7 p a9
 have u9:=t fun p=>o645 g p u5 a7 a8
 have u10:=t fun p=>o1456 g a6 u7 a5 p
 have u11:=f fun p=>o911 g u9 p a1 a0
 have u12:=f fun p=>o589 g a3 p u10
 have u13:=t fun p=>o789 g u11 p a2 u6
 have u14:=t fun p=>o1361 g u0 u8 p u12
 o396 g a4 u13 u14
private lemma r176 (g:Ctx):F g 11 14 15→T g 9 11 12→F g 1 2 4→F g 3 9 11→F g 9 11 14→F g 3 4 9→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=t fun p=>r155 g a0 p a2 a3 a4
 have u1:=t fun p=>o865 g a5 p a4 a0
 o432 g u0 u1 a1
private lemma r177 (g:Ctx):F g 6 8 12→F g 8 12 13→F g 4 5 6→F g 11 13 14→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>r129 g p a2
 have u7:=f fun p=>o1398 g p a0 a1 u0
 have u8:=f fun p=>o1361 g u1 p a0 a1
 have u9:=t fun p=>o846 g p a2 u3 u7
 have u10:=t fun p=>r131 g u7 p u6
 have u11:=f fun p=>o371 g u10 u9 p
 have u12:=f fun p=>o1020 g u10 p u4 u3
 have u13:=f fun p=>o1260 g p u11 u5 u2
 o864 g u12 u13 u8 a3
private lemma r178 (g:Ctx):T g 5 6 8→F g 3 5 7→F g 4 5 6→F g 3 4 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=f fun p=>r129 g p a2
 have u9:=t fun p=>r152 g p a3 a2
 have u10:=f fun p=>r172 g p a1 a2 a3
 have u11:=f fun p=>o148 g a2 u3 p
 have u12:=f fun p=>o229 g u4 p u2
 have u13:=f fun p=>o230 g u4 p u2
 have u14:=f fun p=>o86 g u5 u3 p
 have u15:=t fun p=>o869 g a1 u6 u0 p
 have u16:=t fun p=>o870 g a1 u6 u0 p
 have u17:=t fun p=>o871 g a1 u6 u0 p
 have u18:=t fun p=>o872 g a1 u6 u2 p
 have u19:=t fun p=>o873 g a1 u6 u2 p
 have u20:=t fun p=>o874 g a1 u6 u2 p
 have u21:=f fun p=>o1102 g p a1 u6 u0
 have u22:=t fun p=>o748 g u10 p a2 u3
 have u23:=f fun p=>o147 g u11 u3 p
 have u24:=f fun p=>o85 g u14 u3 p
 have u25:=f fun p=>o598 g u16 p u7
 have u26:=f fun p=>o601 g u19 p u7
 have u27:=t fun p=>o1437 g u17 u13 p u26
 have u28:=f fun p=>r165 g p u10 u26 a2 u15 u25 u18 u20 a3 a0
 have u29:=t fun p=>r169 g p u25 a3 u26 a2 u15 u18 u20
 have u30:=f fun p=>o278 g u27 p u28
 have u31:=f fun p=>o283 g u28 u1 p
 have u32:=t fun p=>o1438 g u17 p u28 u1
 have u33:=t fun p=>r173 g p a0 a1 u9 u28 u8
 have u34:=t fun p=>o879 g u8 p u30 u1
 have u35:=f fun p=>o282 g u31 u1 p
 have u36:=t fun p=>o233 g u4 u32 p
 have u37:=f fun p=>o557 g a0 p u32
 have u38:=t fun p=>o1026 g u33 p u6 u0
 have u39:=t fun p=>o232 g u36 u32 p
 have u40:=t fun p=>o858 g a3 p u37 u13
 have u41:=f fun p=>o435 g u38 p u39
 have u42:=t fun p=>o875 g a1 u41 u12 p
 have u43:=t fun p=>o876 g a1 u41 p u35
 have u44:=t fun p=>o234 g u4 u43 p
 have u45:=f fun p=>o591 g u44 p u7
 have u46:=f fun p=>r174 g p u37 u29 u10 u23 u22 u40 u9 u33 u45 u28
 have u47:=t fun p=>r176 g p u34 u10 u8 u46 u21
 have u48:=t fun p=>o1456 g u42 u47 u28 p
 have u49:=f fun p=>o589 g u36 p u48
 have u50:=t fun p=>r177 g p u49 a2 u26
 have u51:=f fun p=>o423 g p u40 u50
 have u52:=f fun p=>o79 g u51 u24 p
 have u53:=t fun p=>r175 g u51 p u37 u36 u9 u28 u42 u8 u46 u26 u10 u23
 have u54:=t fun p=>o758 g u10 u52 p u46
 have u55:=f fun p=>o320 g u53 u22 p
 o1260 g u54 u55 u6 u2
private lemma r179 (g:Ctx):F g 3 5 7→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r62 g p
 have u7:=f fun p=>r129 g p a2
 have u8:=t fun p=>r152 g p a1 a2
 have u9:=f fun p=>r172 g p a0 a2 a1
 have u10:=f fun p=>r178 g p a0 a2 a1
 have u11:=f fun p=>o197 g u0 u1 p
 have u12:=t fun p=>o856 g a1 p u0 u1
 have u13:=t fun p=>o1346 g u3 u0 u1 p
 have u14:=t fun p=>o56 g p a1 u8
 have u15:=f fun p=>o145 g a2 u10 p
 have u16:=f fun p=>o196 g u11 u1 p
 have u17:=f fun p=>o1015 g u14 p u5 u10
 have u18:=f fun p=>o144 g u15 u10 p
 have u19:=t fun p=>o760 g p u5 u10 u16
 have u20:=t fun p=>o842 g p a2 u10 u16
 have u21:=f fun p=>o1025 g p u5 u10 u16
 have u22:=t fun p=>o749 g u9 p u18 u16
 have u23:=t fun p=>o783 g p a1 u18 u16
 have u24:=f fun p=>o313 g p u14 u20
 have u25:=f fun p=>o371 g u14 u20 p
 have u26:=t fun p=>o611 g p u4 u21 u7
 have u27:=t fun p=>o737 g u4 u21 u7 p
 have u28:=t fun p=>o738 g u4 u21 u7 p
 have u29:=t fun p=>o739 g u4 u21 u7 p
 have u30:=f fun p=>o975 g p u4 u21 u7
 have u31:=f fun p=>o421 g u22 u12 p
 have u32:=f fun p=>o304 g p u23 u20
 have u33:=f fun p=>o937 g p u24 u21 u7
 have u34:=f fun p=>o298 g u26 u19 p
 have u35:=f fun p=>o575 g u3 u27 p
 have u36:=t fun p=>o1357 g u3 u28 u0 p
 have u37:=f fun p=>o579 g u3 u29 p
 have u38:=t fun p=>o1432 g u13 u29 p u2
 have u39:=t fun p=>o1376 g u3 u29 u31 p
 have u40:=t fun p=>o663 g u33 p u35 u2
 have u41:=f fun p=>o591 g u36 p u6
 have u42:=t fun p=>o650 g u32 u30 p u37
 have u43:=f fun p=>o568 g p u39 u6
 have u44:=t fun p=>o1219 g u42 u17 p u41
 have u45:=f fun p=>o1280 g p u38 u25 u43
 have u46:=f fun p=>o1082 g p u44 u34 u43
 o1003 g u40 u9 u46 u45
private lemma r180 (g:Ctx):F g 5 6 8→T g 2 5 7→F g 3 9 11→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>o197 g u0 u1 p
 have u5:=f fun p=>o196 g u4 u1 p
 have u6:=t fun p=>o760 g p u3 a0 u5
 have u7:=f fun p=>o1025 g p u3 a0 u5
 have u8:=f fun p=>o298 g p u6 a1
 o611 g u8 u2 u7 a2
private lemma r181 (g:Ctx):F g 2 3 9→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=t fun p=>o1468 g p
 have u7:=t fun p=>r62 g p
 have u8:=f fun p=>r129 g p a2
 have u9:=t fun p=>r149 g p a2
 have u10:=t fun p=>r152 g p a1 a2
 have u11:=t fun p=>r179 g p a1 a2
 have u12:=t fun p=>o1346 g u3 u0 u1 p
 have u13:=f fun p=>o200 g u0 u5 p
 have u14:=f fun p=>o230 g u6 p u5
 have u15:=t fun p=>o737 g u4 a0 u8 p
 have u16:=t fun p=>o738 g u4 a0 u8 p
 have u17:=t fun p=>o739 g u4 a0 u8 p
 have u18:=f fun p=>o315 g p u9 u11
 have u19:=t fun p=>r101 g p u11
 have u20:=f fun p=>o199 g u13 u5 p
 have u21:=f fun p=>o245 g u12 p u14
 have u22:=t fun p=>o247 g u12 u15 p
 have u23:=t fun p=>o215 g u3 u16 p
 have u24:=f fun p=>o578 g u3 u16 p
 have u25:=t fun p=>o1357 g u3 u16 u0 p
 have u26:=t fun p=>o1432 g u12 u17 p u2
 have u27:=t fun p=>r180 g p u19 u8
 have u28:=t fun p=>o1350 g u3 u15 u20 p
 have u29:=t fun p=>o1378 g u3 u17 u20 p
 have u30:=t fun p=>o672 g u18 a0 p u21
 have u31:=f fun p=>o581 g u23 p u7
 have u32:=f fun p=>o591 g u25 p u7
 have u33:=f fun p=>o559 g u27 p u26
 have u34:=f fun p=>r168 g u27 p u24 u22 u31 u28 u29 a1 a2
 have u35:=t fun p=>o1379 g u3 u17 p u32
 have u36:=t fun p=>o1451 g u17 p u34 u2
 have u37:=f fun p=>o397 g u10 p u35
 o1150 g u30 u36 u37 u33
private lemma r182 (g:Ctx):T g 9 11 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1470 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>o95 g a1 a2 p
 have u10:=f fun p=>r129 g p a2
 have u11:=t fun p=>r149 g p a2
 have u12:=t fun p=>r152 g p a1 a2
 have u13:=t fun p=>r179 g p a1 a2
 have u14:=t fun p=>r181 g p a1 a2
 have u15:=t fun p=>o217 g u3 a0 p
 have u16:=f fun p=>o530 g p u3 a0
 have u17:=f fun p=>o579 g u3 a0 p
 have u18:=t fun p=>o1346 g u3 u0 u1 p
 have u19:=t fun p=>o1381 g u3 a0 p u2
 have u20:=f fun p=>o230 g u6 p u4
 have u21:=f fun p=>o191 g u7 u4 p
 have u22:=t fun p=>o109 g u9 p u13
 have u23:=f fun p=>o387 g u11 u13 p
 have u24:=t fun p=>r101 g p u13
 have u25:=t fun p=>o1022 g u14 p a2 u5
 have u26:=t fun p=>o1389 g u15 u0 u4 p
 have u27:=f fun p=>o290 g p u8 u17
 have u28:=f fun p=>o569 g p u18 a0
 have u29:=t fun p=>o1373 g u19 u0 u1 p
 have u30:=f fun p=>o190 g u21 u4 p
 have u31:=f fun p=>o394 g u12 u22 p
 have u32:=t fun p=>r180 g p u24 u10
 have u33:=f fun p=>o291 g p u8 u27
 have u34:=f fun p=>o598 g u29 p u8
 have u35:=t fun p=>o274 g p u33 a0
 have u36:=t fun p=>o1357 g u3 u35 u0 p
 have u37:=t fun p=>o1358 g u3 u35 u31 p
 have u38:=f fun p=>o591 g u36 p u8
 have u39:=f fun p=>o594 g u37 p u8
 have u40:=t fun p=>o1379 g u3 a0 p u38
 have u41:=t fun p=>o1431 g u18 a0 p u39
 have u42:=t fun p=>o180 g u32 u40 p
 have u43:=f fun p=>o397 g u12 p u40
 have u44:=f fun p=>o558 g u32 p u41
 have u45:=t fun p=>o179 g u42 u40 p
 have u46:=t fun p=>o694 g p u43 u44 u20
 have u47:=t fun p=>o858 g a1 p u44 u20
 have u48:=f fun p=>o413 g u25 p u45
 have u49:=t fun p=>o13 g p a1 u46
 have u50:=t fun p=>o1276 g u47 u40 p u23
 have u51:=f fun p=>o327 g u49 p u50
 have u52:=f fun p=>o336 g p u25 u50
 have u53:=t fun p=>o850 g u51 u48 u28 p
 have u54:=t fun p=>o851 g u51 u48 u30 p
 have u55:=f fun p=>r165 g p u52 u33 a2 u53 u34 u54 u26 a1 u32
 have u56:=t fun p=>r169 g p u34 a1 u33 a2 u53 u54 u26
 r174 g a0 u44 u56 u52 u16 u25 u47 u12 u14 u38 u55
private lemma r183 (g:Ctx):T g 4 5 7→F g 10 12 13→F g 11 13 14→F g 1 2 4→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o95 g a4 a5 p
 have u8:=f fun p=>r129 g p a5
 have u9:=f fun p=>r148 g p a5
 have u10:=t fun p=>r149 g p a5
 have u11:=t fun p=>r152 g p a4 a5
 have u12:=t fun p=>r166 g a1 p a5 a2
 have u13:=t fun p=>r179 g p a4 a5
 have u14:=f fun p=>r182 g p a4 a5
 have u15:=f fun p=>o148 g a5 u5 p
 have u16:=t fun p=>o748 g a3 p a5 u5
 have u17:=f fun p=>o229 g u6 p u4
 have u18:=f fun p=>o230 g u6 p u4
 have u19:=f fun p=>o1119 g p u3 u9 u4
 have u20:=t fun p=>o56 g p a4 u11
 have u21:=f fun p=>o398 g u11 p u12
 have u22:=t fun p=>o109 g u7 p u13
 have u23:=f fun p=>o384 g u10 u13 p
 have u24:=t fun p=>r101 g p u13
 have u25:=f fun p=>o147 g u15 u5 p
 have u26:=f fun p=>o320 g p u16 a0
 have u27:=f fun p=>o103 g a4 u19 p
 have u28:=f fun p=>o371 g u20 p a0
 have u29:=f fun p=>o123 g u22 p u21
 have u30:=t fun p=>o901 g u23 u17 p a2
 have u31:=t fun p=>o902 g u23 p a1 u2
 have u32:=t fun p=>r180 g p u24 u8
 have u33:=t fun p=>o846 g u28 a5 u5 p
 have u34:=f fun p=>o278 g u30 p a1
 have u35:=t fun p=>o231 g u6 u31 p
 have u36:=t fun p=>o1388 g u33 u0 u1 p
 have u37:=t fun p=>o1392 g u33 u29 u17 p
 have u38:=t fun p=>o879 g u8 p u34 u2
 have u39:=t fun p=>o1438 g u36 p a1 u2
 have u40:=t fun p=>r176 g p u38 a3 u8 u14 u27
 have u41:=f fun p=>o557 g u32 p u39
 have u42:=t fun p=>o1456 g u37 u40 a1 p
 have u43:=t fun p=>o858 g a4 p u41 u18
 have u44:=t fun p=>r175 g p u26 u41 u35 u11 a1 u37 u8 u14 a2 a3 u25
 have u45:=f fun p=>o589 g u35 p u42
 have u46:=f fun p=>o423 g u44 u43 p
 o1398 g u33 u46 u45 u2
private lemma r184 (g:Ctx):F g 10 12 13→F g 1 2 4→F g 11 13 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1466 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1470 g p
 have u7:=f fun p=>r129 g p a4
 have u8:=f fun p=>r148 g p a4
 have u9:=t fun p=>r149 g p a4
 have u10:=t fun p=>r166 g a0 p a4 a2
 have u11:=t fun p=>r179 g p a3 a4
 have u12:=f fun p=>r182 g p a3 a4
 have u13:=f fun p=>r183 g p a0 a2 a1 a3 a4
 have u14:=f fun p=>o200 g u0 u4 p
 have u15:=f fun p=>o229 g u5 p u4
 have u16:=f fun p=>o230 g u5 p u4
 have u17:=f fun p=>o1119 g p u3 u8 u4
 have u18:=f fun p=>o384 g u9 u11 p
 have u19:=f fun p=>o386 g u9 u11 p
 have u20:=t fun p=>r101 g p u11
 have u21:=t fun p=>o885 g u13 u6 u1 p
 have u22:=f fun p=>o1260 g p u13 u6 u4
 have u23:=f fun p=>o203 g u14 u15 p
 have u24:=f fun p=>o103 g a3 u17 p
 have u25:=t fun p=>o891 g u13 u18 u15 p
 have u26:=t fun p=>o892 g u13 u18 p a0
 have u27:=f fun p=>o1265 g p u10 u13 u19
 have u28:=t fun p=>r180 g p u20 u7
 have u29:=t fun p=>o1438 g u21 p a0 u2
 have u30:=t fun p=>o864 g u24 u22 p a2
 have u31:=t fun p=>o865 g u24 u22 u12 p
 have u32:=t fun p=>o231 g u5 u26 p
 have u33:=t fun p=>o750 g a1 p u27 u23
 have u34:=f fun p=>o557 g u28 p u29
 have u35:=t fun p=>o1456 g u25 u31 a0 p
 have u36:=t fun p=>o858 g a3 p u34 u16
 have u37:=f fun p=>o589 g u32 p u35
 have u38:=f fun p=>o423 g u33 u36 p
 o1361 g u3 u30 u38 u37
private lemma r185 (g:Ctx):T g 6 8 12→T g 10 12 13→F g 11 13 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1470 g p
 have u6:=f fun p=>r129 g p a4
 have u7:=t fun p=>r152 g p a3 a4
 have u8:=t fun p=>r179 g p a3 a4
 have u9:=t fun p=>r181 g p a3 a4
 have u10:=f fun p=>r182 g p a3 a4
 have u11:=t fun p=>o1351 g a0 u0 u1 p
 have u12:=t fun p=>o1352 g a0 u0 u2 p
 have u13:=f fun p=>o583 g u4 p a1
 have u14:=f fun p=>o191 g u5 u2 p
 have u15:=t fun p=>o56 g p a3 u7
 have u16:=t fun p=>r101 g p u8
 have u17:=t fun p=>o1022 g u9 p a4 u3
 have u18:=f fun p=>o273 g u10 a2 p
 have u19:=f fun p=>o190 g u14 u2 p
 have u20:=t fun p=>r180 g p u16 u6
 have u21:=t fun p=>o1311 g u20 a0 p u13
 have u22:=f fun p=>r168 g u20 a1 a2 u11 u18 u12 p a3 a4
 have u23:=f fun p=>o412 g u17 p u21
 have u24:=t fun p=>o889 g p u5 u2 u22
 have u25:=t fun p=>o852 g p u23 u19 u22
 o371 g u15 u25 u24
private lemma r186 (g:Ctx):F g 3 4 5→T g 10 12 13→F g 11 13 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>r182 g p a3 a4
 have u4:=f fun p=>r185 g p a1 a2 a3 a4
 have u5:=t fun p=>o844 g a0 a4 u2 p
 have u6:=t fun p=>o846 g a0 a4 u2 p
 have u7:=f fun p=>o273 g u3 a2 p
 have u8:=t fun p=>o843 g a0 a4 p u4
 have u9:=t fun p=>o204 g u4 p u5
 have u10:=t fun p=>o1353 g u5 u0 u1 p
 have u11:=t fun p=>o1389 g u6 u0 u1 p
 r168 g u8 a1 a2 u9 u7 u10 u11 a3 a4
private lemma r187 (g:Ctx):T g 10 12 13→F g 11 13 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1470 g p
 have u3:=f fun p=>r129 g p a3
 have u4:=t fun p=>r152 g p a2 a3
 have u5:=t fun p=>r179 g p a2 a3
 have u6:=f fun p=>r182 g p a2 a3
 have u7:=t fun p=>r186 g p a0 a1 a2 a3
 have u8:=t fun p=>o56 g p a2 u4
 have u9:=t fun p=>r101 g p u5
 have u10:=f fun p=>o273 g u6 a1 p
 have u11:=f fun p=>o371 g u8 u7 p
 have u12:=t fun p=>r180 g p u9 u3
 have u13:=t fun p=>o884 g u11 u2 u0 p
 have u14:=t fun p=>o887 g u11 u2 u1 p
 have u15:=t fun p=>o889 g u11 u2 u1 p
 r168 g u12 a0 a1 u13 u10 u14 u15 a2 a3
private lemma r188 (g:Ctx):F g 11 13 14→F g 3 4 6→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=f fun p=>r129 g p a2
 have u6:=f fun p=>r148 g p a2
 have u7:=t fun p=>r181 g p a1 a2
 have u8:=f fun p=>r187 g p a0 a1 a2
 have u9:=f fun p=>o197 g u0 u1 p
 have u10:=t fun p=>o856 g a1 p u0 u1
 have u11:=f fun p=>o1119 g p u2 u6 u3
 have u12:=t fun p=>o1022 g u7 p a2 u4
 have u13:=t fun p=>r166 g u8 p a2 a0
 have u14:=t fun p=>r184 g u8 p a0 a1 a2
 have u15:=f fun p=>o196 g u9 u1 p
 have u16:=f fun p=>o103 g a1 u11 p
 have u17:=f fun p=>o337 g u14 p u10
 have u18:=t fun p=>o1023 g u7 u17 p u15
 r171 g u12 u17 u16 u13 u18 a0 u5 u14
private lemma r189 (g:Ctx):F g 8 11 13→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>o1470 g p
 have u5:=f fun p=>r129 g p a1
 have u6:=f fun p=>r148 g p a1
 have u7:=f fun p=>o1371 g p u0 u1 a0
 have u8:=t fun p=>o888 g p u4 u1 a0
 have u9:=t fun p=>o764 g p u3 u2 u7
 have u10:=t fun p=>o845 g p a1 u2 u7
 have u11:=t fun p=>r138 g u9 u6 p u5
 o371 g u11 u10 u8
private lemma r190 (g:Ctx):F g 6 8 12→F g 0 1 2→F g 10 12 13→F g 6 8 10→T g 1 2 6→F g 4 5 6→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=f fun p=>r129 g p a5
 have u10:=f fun p=>r148 g p a5
 have u11:=t fun p=>r189 g p a5
 have u12:=f fun p=>o198 g u0 a3 p
 have u13:=t fun p=>o905 g a3 p a2 u1
 have u14:=f fun p=>o229 g u6 p u4
 have u15:=f fun p=>o230 g u6 p u4
 have u16:=t fun p=>o38 g p u7 a4
 have u17:=f fun p=>o131 g u10 u4 p
 have u18:=f fun p=>o601 g u11 p u8
 have u19:=t fun p=>o233 g u6 u13 p
 have u20:=t fun p=>r138 g u16 u10 p u9
 have u21:=f fun p=>o132 g u17 u14 p
 have u22:=t fun p=>r177 g a0 p a5 u18
 have u23:=t fun p=>r188 g u18 p a5
 have u24:=f fun p=>o1020 g u20 p u7 u5
 have u25:=t fun p=>o616 g a1 u3 p u21
 have u26:=t fun p=>o240 g u19 u22 p
 have u27:=f fun p=>o589 g u19 u22 p
 have u28:=f fun p=>o374 g u20 u23 p
 have u29:=f fun p=>o591 g u26 p u8
 have u30:=t fun p=>o896 g u28 u12 u14 p
 have u31:=f fun p=>o1262 g p u28 u0 u4
 have u32:=f fun p=>o1456 g u30 p a2 u27
 have u33:=t fun p=>o865 g u24 u31 p u32
 have u34:=t fun p=>o1379 g u2 u33 p u29
 have u35:=f fun p=>o347 g a4 p u34
 have u36:=f fun p=>o1054 g p u35 a3 u15
 have u37:=f fun p=>o1060 g u25 p u35 a0
 have u38:=t fun p=>o619 g a1 u3 u36 p
 o1222 g u38 u37 a2 u1
private lemma r191 (g:Ctx):T g 1 2 4→T g 5 6 8→F g 10 12 13→F g 4 5 6→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>r189 g p a3
 have u11:=t fun p=>o1346 g u3 u0 u1 p
 have u12:=t fun p=>o18 g u4 p a0
 have u13:=t fun p=>o20 g u4 p a0
 have u14:=f fun p=>o230 g u7 p u5
 have u15:=f fun p=>o601 g u10 p u9
 have u16:=f fun p=>o1020 g u13 p u8 u6
 have u17:=t fun p=>r188 g u15 p a3
 have u18:=t fun p=>o43 g u12 u17 p
 have u19:=f fun p=>o352 g u12 u17 p
 have u20:=t fun p=>o1014 g u13 u17 p a3
 have u21:=t fun p=>o42 g u18 u17 p
 have u22:=t fun p=>o893 g u19 u0 u1 p
 have u23:=f fun p=>o1262 g p u19 u0 u5
 have u24:=f fun p=>o294 g p a0 u20
 have u25:=t fun p=>o35 g a0 u21 p
 have u26:=t fun p=>o1438 g u22 p a2 u2
 have u27:=f fun p=>o557 g a1 p u26
 have u28:=t fun p=>r190 g p u24 a2 u27 u25 a3
 have u29:=f fun p=>o346 g u25 p u28
 have u30:=f fun p=>o559 g a1 u28 p
 have u31:=f fun p=>o1054 g p u29 u27 u14
 have u32:=f fun p=>o1432 g u11 p u30 u2
 have u33:=t fun p=>o619 g u24 u4 u31 p
 o1220 g u33 u16 u23 u32
private lemma r192 (g:Ctx):F g 8 12 13→F g 6 8 10→F g 1 2 4→F g 4 5 6→False:=
 fun a0 a1 _a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=f fun p=>o1470 g p
 have u11:=t fun p=>r62 g p
 have u12:=f fun p=>r129 g p a3
 have u13:=t fun p=>r189 g p a3
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=f fun p=>o148 g a3 u7 p
 have u16:=f fun p=>o172 g u2 p u7
 have u17:=f fun p=>o230 g u8 p u6
 have u18:=f fun p=>o601 g u13 p u11
 have u19:=f fun p=>o1432 g u14 p a0 u3
 have u20:=f fun p=>o147 g u15 u7 p
 have u21:=f fun p=>o153 g u15 u16 p
 have u22:=t fun p=>r177 g p a0 a3 u18
 have u23:=t fun p=>r188 g u18 p a3
 have u24:=f fun p=>o138 g u12 u19 p
 have u25:=t fun p=>o739 g u5 p u12 u19
 have u26:=t fun p=>r147 g p u12 u21 u20
 have u27:=f fun p=>o460 g u23 p u22
 have u28:=f fun p=>o137 g u24 u19 p
 have u29:=t fun p=>o1026 g u25 p u10 u1
 have u30:=f fun p=>o1020 g u26 p u9 u7
 have u31:=f fun p=>o1263 g p u27 a1 u17
 have u32:=t fun p=>o691 g p u30 u31 u19
 have u33:=t fun p=>o786 g p u30 u31 u19
 have u34:=t fun p=>o954 g u33 u23 p u9
 have u35:=f fun p=>o298 g p u34 u29
 have u36:=t fun p=>o619 g u35 u5 p u28
 have u37:=t fun p=>o915 g u32 u23 u35 p
 have u38:=t fun p=>o1054 g u36 p a1 u17
 o346 g u37 u38 u22
private lemma r193 (g:Ctx):T g 5 6 8→F g 10 12 13→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=f fun p=>r129 g p a2
 have u12:=t fun p=>r189 g p a2
 have u13:=f fun p=>r191 g p a0 a1 a2
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=f fun p=>o148 g a2 u6 p
 have u16:=f fun p=>o172 g u2 p u6
 have u17:=f fun p=>o230 g u7 p u5
 have u18:=f fun p=>o601 g u12 p u10
 have u19:=f fun p=>o147 g u15 u6 p
 have u20:=f fun p=>o153 g u15 u16 p
 have u21:=f fun p=>o245 g u14 p u17
 have u22:=t fun p=>r184 g a1 u13 u18 p a2
 have u23:=t fun p=>r147 g p u11 u20 u19
 have u24:=f fun p=>o374 g u23 u22 p
 have u25:=f fun p=>o375 g u23 u22 p
 have u26:=f fun p=>o1020 g u23 p u8 u6
 have u27:=t fun p=>o893 g u24 u0 u1 p
 have u28:=f fun p=>o1262 g p u24 u0 u5
 have u29:=t fun p=>o1438 g u27 p a1 u3
 have u30:=t fun p=>o864 g u26 u28 p u18
 have u31:=t fun p=>o233 g u7 u29 p
 have u32:=f fun p=>o557 g a0 p u29
 have u33:=t fun p=>o1357 g u4 u30 u0 p
 have u34:=t fun p=>o897 g u25 u32 u17 p
 have u35:=t fun p=>r192 g p u32 u13 a2
 have u36:=t fun p=>o239 g u33 u35 p
 have u37:=f fun p=>o559 g a0 p u35
 have u38:=f fun p=>o589 g u31 u35 p
 have u39:=f fun p=>o554 g u2 p u36
 have u40:=f fun p=>o1456 g u34 p a1 u38
 have u41:=t fun p=>o865 g u26 u28 p u40
 have u42:=t fun p=>o1451 g u41 p a1 u3
 have u43:=f fun p=>o1266 g p u42 u24 u39
 have u44:=t fun p=>o689 g p u26 u43 u21
 have u45:=t fun p=>o755 g u13 p u43 u21
 have u46:=t fun p=>o784 g p u26 u43 u21
 have u47:=t fun p=>o1028 g u45 p u9 u1
 have u48:=t fun p=>o954 g u46 u22 p u8
 have u49:=f fun p=>o298 g p u48 u47
 have u50:=t fun p=>o915 g u44 u22 u49 p
 r190 g u37 u49 a1 u32 u50 a2
private lemma r194 (g:Ctx):F g 10 12 13→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=f fun p=>r129 g p a1
 have u12:=t fun p=>r189 g p a1
 have u13:=f fun p=>r193 g p a0 a1
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=f fun p=>o200 g u0 u6 p
 have u16:=f fun p=>o148 g a1 u7 p
 have u17:=f fun p=>o172 g u2 p u7
 have u18:=f fun p=>o230 g u8 p u6
 have u19:=f fun p=>o601 g u12 p u10
 have u20:=f fun p=>r170 g u13 p a1
 have u21:=f fun p=>r180 g u13 p u11
 have u22:=t fun p=>o202 g u15 p u4
 have u23:=f fun p=>o147 g u16 u7 p
 have u24:=f fun p=>o153 g u16 u17 p
 have u25:=f fun p=>o245 g u14 p u18
 have u26:=t fun p=>r188 g u19 p a1
 have u27:=f fun p=>o1026 g p u21 u9 u1
 have u28:=f fun p=>o1028 g p u21 u9 u1
 have u29:=t fun p=>r147 g p u11 u24 u23
 have u30:=t fun p=>o739 g u5 u27 u11 p
 have u31:=t fun p=>o755 g u20 u28 p u25
 have u32:=f fun p=>o374 g u29 u26 p
 have u33:=t fun p=>o1425 g u22 u30 p u3
 have u34:=t fun p=>o1451 g u30 p a0 u3
 have u35:=f fun p=>o554 g u2 p u33
 o1266 g u31 u34 u32 u35
private lemma r195 (g:Ctx):T g 6 10 12→T g 1 11 12→T g 8 12 13→F g 4 5 6→F g 1 2 4→T g 9 11 15→T g 4 8 10→T g 10 12 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1469 g p
 have u4:=t fun p=>r62 g p
 have u5:=f fun p=>r129 g p a3
 have u6:=t fun p=>r189 g p a3
 have u7:=t fun p=>r194 g p a3
 have u8:=f fun p=>o561 g p a0 a7
 have u9:=f fun p=>o582 g a0 a7 p
 have u10:=f fun p=>o197 g u0 u1 p
 have u11:=f fun p=>o531 g p u2 a5
 have u12:=t fun p=>o1346 g u2 u0 u1 p
 have u13:=f fun p=>o601 g u6 p u4
 have u14:=f fun p=>o1033 g p a6 u3 u8
 have u15:=f fun p=>o157 g u11 u10 p
 have u16:=t fun p=>o1440 g u12 a5 p u9
 have u17:=t fun p=>r187 g u7 u13 p a3
 have u18:=t fun p=>o1003 g a1 a4 u14 p
 have u19:=t fun p=>r147 g p u5 u15 u11
 have u20:=t fun p=>o1279 g u18 a2 a3 p
 have u21:=f fun p=>o378 g u19 u17 p
 have u22:=f fun p=>o565 g u20 p u4
 o1296 g u18 u16 u21 u22
private lemma r196 (g:Ctx):T g 4 8 12→F g 6 10 14→T g 10 12 14→T g 9 11 14→T g 9 11 15→F g 4 6 10→T g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1295 g a0 p a5 a1
 have u7:=t fun p=>o1346 g u4 u0 u1 p
 have u8:=f fun p=>o200 g u0 u5 p
 have u9:=t fun p=>o1432 g u7 a3 p u3
 have u10:=t fun p=>o1440 g u7 a4 u6 p
 have u11:=t fun p=>o202 g u8 p u4
 have u12:=t fun p=>o1281 g a0 u9 a5 p
 have u13:=f fun p=>o593 g p a2 u10
 have u14:=f fun p=>o222 g u12 p a1
 have u15:=t fun p=>o1348 g u4 a6 p u13
 have u16:=t fun p=>o1424 g u11 a3 p u14
 o553 g u2 u15 u16
private lemma r197 (g:Ctx):T g 2 4 8→T g 4 8 13→T g 9 11 14→F g 2 5 10→T g 4 8 10→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=t fun p=>r62 g p
 have u4:=t fun p=>o1083 g a0 a1 a3 p
 have u5:=f fun p=>o431 g a0 a4 p
 have u6:=t fun p=>o1346 g u2 u0 u1 p
 have u7:=f fun p=>o573 g u4 p u3
 o1431 g u6 a2 u5 u7
private lemma r198 (g:Ctx):F g 5 6 8→T g 9 11 14→F g 4 5 6→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=f fun p=>r129 g p a2
 have u12:=f fun p=>r170 g a0 p a2
 have u13:=t fun p=>r182 g a1 p a2
 have u14:=t fun p=>r189 g p a2
 have u15:=t fun p=>r194 g p a2
 have u16:=f fun p=>o197 g u0 u1 p
 have u17:=f fun p=>o530 g p u4 a1
 have u18:=f fun p=>o579 g u4 a1 p
 have u19:=t fun p=>o1346 g u4 u0 u1 p
 have u20:=f fun p=>r180 g a0 p u11
 have u21:=t fun p=>o97 g p a2 u13
 have u22:=f fun p=>o601 g u14 p u10
 have u23:=f fun p=>o583 g u7 p u15
 have u24:=f fun p=>o157 g u17 u16 p
 have u25:=t fun p=>o1432 g u19 a1 p u3
 have u26:=t fun p=>o685 g p u20 u9 u1
 have u27:=t fun p=>o772 g p u20 u9 u1
 have u28:=f fun p=>o1026 g p u20 u9 u1
 have u29:=f fun p=>o1053 g p u20 u9 u6
 have u30:=t fun p=>o274 g p u22 a1
 have u31:=t fun p=>o1430 g u19 a1 u23 p
 have u32:=t fun p=>r147 g p u11 u24 u17
 have u33:=t fun p=>o611 g p u5 u28 u11
 have u34:=t fun p=>o737 g u5 u28 u11 p
 have u35:=t fun p=>o740 g u5 u28 u11 p
 have u36:=t fun p=>o745 g u5 u29 p u22
 have u37:=t fun p=>o746 g u5 u29 p u18
 have u38:=t fun p=>o1357 g u4 u30 u0 p
 have u39:=f fun p=>o313 g p u32 u21
 have u40:=f fun p=>o376 g u32 u13 p
 have u41:=f fun p=>o378 g u32 u13 p
 have u42:=f fun p=>o1015 g u32 p u8 a0
 have u43:=t fun p=>o1 g u33 u26 p
 have u44:=f fun p=>o299 g u33 u27 p
 have u45:=f fun p=>o575 g u4 u34 p
 have u46:=f fun p=>o591 g u38 p u10
 have u47:=f fun p=>o937 g p u39 u28 u11
 have u48:=f fun p=>o312 g u43 p u2
 have u49:=t fun p=>o141 g p u45 u36
 have u50:=t fun p=>o1219 g u37 u42 p u46
 have u51:=t fun p=>o663 g u47 p u45 u3
 have u52:=t fun p=>o1167 g u49 u42 p u23
 have u53:=f fun p=>r195 g p u51 u25 a2 u12 u35 u52 u31
 have u54:=f fun p=>r197 g p u50 a1 u44 u52
 have u55:=t fun p=>o1011 g u51 u48 p u53
 have u56:=t fun p=>o1003 g u51 u12 u54 p
 have u57:=t fun p=>o1279 g u56 u25 a2 p
 have u58:=t fun p=>r196 g u56 p u31 a1 u35 u40 u34
 have u59:=f fun p=>o565 g u57 p u10
 have u60:=f fun p=>o562 g u55 u58 p
 have u61:=f fun p=>o1294 g u52 p u41 u59
 o1439 g u19 u35 u61 u60
private lemma r199 (g:Ctx):F g 2 4 8→F g 1 2 4→F g 3 9 11→F g 0 2 3→T g 9 11 14→T g 5 6 8→F g 4 6 10→F g 4 9 11→T g 9 11 13→F g 4 8 12→T g 2 4 6→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1462 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1466 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>o1003 g p a1 a0 a9
 have u11:=f fun p=>o78 g a10 p a0
 have u12:=f fun p=>o197 g u0 u1 p
 have u13:=f fun p=>o556 g a5 p u2
 have u14:=f fun p=>o425 g a10 p u4
 have u15:=t fun p=>o1346 g u4 u0 u1 p
 have u16:=t fun p=>o1357 g u4 a8 u0 p
 have u17:=f fun p=>o230 g u6 p u5
 have u18:=f fun p=>o73 g a10 p u7
 have u19:=f fun p=>o191 g u8 u5 p
 have u20:=f fun p=>o83 g u7 u11 p
 have u21:=f fun p=>o157 g u14 u12 p
 have u22:=f fun p=>o159 g u14 u13 p
 have u23:=f fun p=>o591 g u16 p u9
 have u24:=t fun p=>o753 g a1 a0 p u17
 have u25:=t fun p=>r182 g a4 p u18
 have u26:=f fun p=>o190 g u19 u5 p
 have u27:=t fun p=>r147 g p a2 u21 u14
 have u28:=f fun p=>o82 g a0 u22 p
 have u29:=t fun p=>o754 g a1 a0 p u23
 have u30:=t fun p=>o160 g a6 p u24
 have u31:=t fun p=>o97 g p u18 u25
 have u32:=t fun p=>o756 g a1 u28 a7 p
 have u33:=f fun p=>o558 g a5 u30 p
 have u34:=f fun p=>o371 g u27 u31 p
 have u35:=f fun p=>o575 g u4 u32 p
 have u36:=t fun p=>o1431 g u15 a4 u33 p
 have u37:=t fun p=>o663 g p u10 u35 u3
 have u38:=f fun p=>o594 g p u36 u9
 have u39:=t fun p=>o937 g u37 a3 p a2
 have u40:=t fun p=>o938 g u37 p u20 u26
 have u41:=t fun p=>o1291 g u29 u34 p u38
 have u42:=t fun p=>o1026 g u39 p u8 u1
 o324 g u40 u42 u41
private lemma r200 (g:Ctx):T g 2 5 7→F g 3 4 8→F g 4 8 9→T g 3 4 6→T g 1 3 6→T g 5 7 10→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1469 g p
 have u1:=f fun p=>o324 g p a0 a5
 have u2:=f fun p=>o339 g p a0 a5
 have u3:=f fun p=>o912 g p a4 u1 u0
 have u4:=f fun p=>o954 g p a3 u2 u0
 o638 g u3 u4 a1 a2
private lemma r201 (g:Ctx):T g 4 8 10→T g 2 4 8→T g 9 11 14→F g 3 9 11→F g 4 8 9→T g 3 4 6→T g 5 6 8→T g 9 11 13→T g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r62 g p
 have u7:=f fun p=>o431 g a1 a0 p
 have u8:=t fun p=>o57 g a8 a5 p
 have u9:=f fun p=>o314 g p a8 a5
 have u10:=f fun p=>o381 g a8 p a0
 have u11:=f fun p=>o579 g u2 a2 p
 have u12:=t fun p=>o1346 g u2 u0 u1 p
 have u13:=t fun p=>o1357 g u2 a7 u0 p
 have u14:=t fun p=>o1431 g u12 a2 u7 p
 have u15:=f fun p=>o591 g u13 p u6
 have u16:=f fun p=>o573 g p u14 u6
 have u17:=f fun p=>o594 g p u14 u6
 have u18:=t fun p=>o1379 g u2 a2 p u15
 have u19:=t fun p=>o1358 g u2 a7 p u17
 have u20:=t fun p=>o1319 g a6 u18 p u17
 have u21:=f fun p=>o394 g u8 p u19
 have u22:=t fun p=>o788 g p u21 u0 u1
 have u23:=f fun p=>r200 g p u10 a4 a5 u22 u20
 have u24:=t fun p=>o772 g p u23 u5 u1
 have u25:=f fun p=>o1026 g p u23 u5 u1
 have u26:=f fun p=>o1053 g p u23 u5 u4
 have u27:=t fun p=>o611 g p u3 u25 a3
 have u28:=t fun p=>o680 g u9 u26 p u11
 have u29:=f fun p=>o299 g u27 u24 p
 have u30:=t fun p=>o1219 g u28 u10 p u15
 o1083 g a1 u30 u29 u16
private lemma r202 (g:Ctx):F g 2 5 7→F g 4 8 10→F g 8 10 12→F g 3 9 11→F g 0 2 3→T g 2 3 4→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1460 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1470 g p
 have u4:=f fun p=>o1016 g a5 p a0 u3
 have u5:=f fun p=>o1026 g p a0 u3 u0
 have u6:=f fun p=>o1053 g p a0 u3 u2
 have u7:=f fun p=>o1167 g p u4 a1 a2
 have u8:=t fun p=>o673 g a4 u5 a3 p
 have u9:=t fun p=>o679 g a4 u6 u7 p
 o575 g u1 u8 u9
private lemma r203 (g:Ctx):F g 7 10 13→T g 2 5 7→F g 4 9 11→T g 3 4 6→F g 3 4 9→T g 2 3 6→T g 6 8 13→T g 5 6 8→T g 9 11 13→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1469 g p
 have u4:=t fun p=>o1319 g a7 a6 p a0
 have u5:=t fun p=>o1358 g u2 a8 p a0
 have u6:=f fun p=>o324 g p a1 u4
 have u7:=f fun p=>o339 g p a1 u4
 have u8:=f fun p=>o394 g a5 p u5
 have u9:=f fun p=>o954 g p a3 u7 u3
 have u10:=t fun p=>o788 g p u8 u0 u1
 have u11:=t fun p=>o639 g p u9 a4 a2
 o912 g u11 u10 u6 u3
private lemma r204 (g:Ctx):F g 1 2 4→T g 5 6 8→F g 8 10 12→T g 3 4 6→T g 9 11 14→T g 9 11 13→F g 3 9 11→T g 2 3 4→F g 4 8 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>o57 g a7 a3 p
 have u11:=f fun p=>o314 g p a7 a3
 have u12:=f fun p=>o374 g a7 a3 p
 have u13:=f fun p=>o376 g a7 a3 p
 have u14:=f fun p=>o377 g a7 a3 p
 have u15:=t fun p=>o1346 g u3 u0 u1 p
 have u16:=t fun p=>o1357 g u3 a5 u0 p
 have u17:=f fun p=>o230 g u7 p u5
 have u18:=f fun p=>o1020 g a7 p u8 u6
 have u19:=t fun p=>o55 g u10 a3 p
 have u20:=f fun p=>o1262 g p u12 u0 u5
 have u21:=t fun p=>o1432 g u15 a4 p u2
 have u22:=f fun p=>o591 g u16 p u9
 have u23:=f fun p=>o559 g a1 p u21
 have u24:=t fun p=>o1379 g u3 a4 p u22
 have u25:=f fun p=>o163 g u14 u23 p
 have u26:=f fun p=>o397 g u10 p u24
 have u27:=t fun p=>r199 g p a0 a6 u11 a4 a1 u13 u20 a5 u25 u19
 have u28:=f fun p=>r201 g p u27 a4 a6 a8 a3 a1 a5 a7
 have u29:=t fun p=>r202 g p u28 a2 a6 u11 a7
 have u30:=t fun p=>r203 g p u29 u20 a3 u18 u10 u24 a1 a5
 have u31:=f fun p=>o594 g u30 p u9
 have u32:=t fun p=>o1431 g u15 a4 p u31
 have u33:=f fun p=>o558 g a1 p u32
 have u34:=f fun p=>o1169 g p u26 u33 a2
 have u35:=f fun p=>o1349 g u3 p u33 a2
 have u36:=t fun p=>o690 g p u18 u20 u35
 have u37:=t fun p=>o785 g p u18 u20 u35
 have u38:=t fun p=>o954 g u37 a3 p u8
 have u39:=f fun p=>o298 g p u38 u29
 have u40:=t fun p=>o617 g u39 u4 p u34
 have u41:=t fun p=>o915 g u36 a3 u39 p
 have u42:=t fun p=>o1054 g u40 p u33 u17
 o347 g u41 u42 u24
private lemma r205 (g:Ctx):T g 9 11 14→F g 4 5 6→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>r129 g p a1
 have u11:=t fun p=>r149 g p a1
 have u12:=t fun p=>r182 g a0 p a1
 have u13:=t fun p=>r189 g p a1
 have u14:=t fun p=>r194 g p a1
 have u15:=t fun p=>r198 g p a0 a1
 have u16:=f fun p=>o197 g u0 u1 p
 have u17:=f fun p=>o530 g p u2 a0
 have u18:=t fun p=>o1346 g u2 u0 u1 p
 have u19:=f fun p=>o230 g u6 p u4
 have u20:=t fun p=>o97 g p a1 u12
 have u21:=f fun p=>o601 g u13 p u9
 have u22:=f fun p=>o583 g u6 p u14
 have u23:=f fun p=>o157 g u17 u16 p
 have u24:=f fun p=>o546 g p u18 a0
 have u25:=t fun p=>o52 g u11 u20 p
 have u26:=t fun p=>o274 g p u21 a0
 have u27:=t fun p=>r147 g p u10 u23 u17
 have u28:=t fun p=>o1357 g u2 u26 u0 p
 have u29:=t fun p=>o57 g u27 u12 p
 have u30:=f fun p=>o371 g u27 u20 p
 have u31:=f fun p=>o1020 g u27 p u7 u5
 have u32:=t fun p=>r204 g p u15 u22 u12 a0 u26 u10 u27 u24
 have u33:=f fun p=>o591 g u28 p u9
 have u34:=t fun p=>o55 g u29 u12 p
 have u35:=f fun p=>o1260 g p u30 u8 u4
 have u36:=f fun p=>o294 g p u32 u25
 have u37:=t fun p=>o1379 g u2 a0 p u33
 have u38:=t fun p=>o36 g u32 u34 p
 have u39:=t fun p=>o611 g u36 u3 p u10
 have u40:=f fun p=>o397 g u29 p u37
 have u41:=f fun p=>o347 g u38 p u37
 have u42:=t fun p=>o1026 g u39 p u8 u1
 have u43:=t fun p=>r203 g p u42 u35 u12 u31 u29 u37 u15 u26
 have u44:=f fun p=>o594 g u43 p u9
 have u45:=t fun p=>o1431 g u18 a0 p u44
 have u46:=f fun p=>o558 g u15 p u45
 have u47:=f fun p=>o1054 g p u41 u46 u19
 have u48:=f fun p=>o1169 g p u40 u46 u22
 o617 g u36 u3 u47 u48
private lemma r206 (g:Ctx):F g 2 6 8→F g 0 1 2→T g 2 3 11→T g 5 6 8→T g 8 11 14→T g 11 14 15→T g 10 12 13→F g 6 7 10→F g 3 4 9→F g 4 9 11→T g 8 11 12→F g 10 13 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o230 g u4 p u3
 have u6:=t fun p=>o1054 g a2 a0 p u5
 have u7:=f fun p=>o558 g a3 u6 p
 have u8:=f fun p=>o1435 g a10 p u7 a11
 have u9:=t fun p=>o862 g a8 a9 p u8
 have u10:=f fun p=>o575 g u1 u9 p
 have u11:=f fun p=>o577 g u1 u9 p
 have u12:=t fun p=>o1347 g u1 u9 u0 p
 have u13:=t fun p=>o1348 g u1 u9 a7 p
 have u14:=t fun p=>o288 g u11 p a5
 have u15:=f fun p=>o592 g u13 a6 p
 have u16:=f fun p=>o590 g u12 p u14
 have u17:=t fun p=>o1445 g a4 a5 p u15
 have u18:=f fun p=>o559 g a3 p u17
 have u19:=f fun p=>o1064 g a2 p a0 u18
 have u20:=f fun p=>o1098 g p a0 u18 u16
 have u21:=f fun p=>o1252 g p u19 u10 u15
 o625 g a1 u2 u20 u21
private lemma r207 (g:Ctx):F g 4 5 6→False:=
 fun a0=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=f fun p=>r129 g p a0
 have u11:=f fun p=>r148 g p a0
 have u12:=t fun p=>r189 g p a0
 have u13:=t fun p=>r194 g p a0
 have u14:=f fun p=>r205 g p a0
 have u15:=f fun p=>o197 g u0 u1 p
 have u16:=f fun p=>o230 g u6 p u4
 have u17:=f fun p=>o601 g u12 p u9
 have u18:=f fun p=>o583 g u6 p u13
 have u19:=f fun p=>o138 g u10 u14 p
 have u20:=t fun p=>o739 g u3 p u10 u14
 have u21:=f fun p=>o196 g u15 u1 p
 have u22:=t fun p=>r187 g u13 u17 p a0
 have u23:=t fun p=>r144 g u14 u18 u10 p u11
 have u24:=f fun p=>o137 g u19 u14 p
 have u25:=t fun p=>o1026 g u20 p u8 u1
 have u26:=t fun p=>o1027 g u20 p u0 u1
 have u27:=t fun p=>o1025 g u20 u7 p u21
 have u28:=f fun p=>o374 g u23 u22 p
 have u29:=f fun p=>o375 g u23 u22 p
 have u30:=f fun p=>o1020 g u23 p u7 u5
 have u31:=t fun p=>o894 g u28 u0 u4 p
 have u32:=t fun p=>o895 g u28 u0 u4 p
 have u33:=f fun p=>o1262 g p u28 u0 u4
 have u34:=t fun p=>o691 g p u30 u33 u14
 have u35:=t fun p=>o786 g p u30 u33 u14
 have u36:=t fun p=>o864 g u30 u33 p u17
 have u37:=t fun p=>o865 g u30 u33 u14 p
 have u38:=f fun p=>o1223 g p u30 u33 u14
 have u39:=t fun p=>o954 g u35 u22 p u7
 have u40:=t fun p=>o1444 g u32 u37 u16 p
 have u41:=f fun p=>o298 g p u39 u25
 have u42:=t fun p=>o281 g u40 u37 p
 have u43:=t fun p=>o619 g u41 u3 p u24
 have u44:=t fun p=>o622 g u41 u3 p u38
 have u45:=t fun p=>o915 g u34 u22 u41 p
 have u46:=f fun p=>o588 g u6 p u42
 have u47:=t fun p=>o1069 g u44 u7 u5 p
 have u48:=f fun p=>o344 g u45 u26 p
 have u49:=t fun p=>o1358 g u2 u36 u48 p
 have u50:=f fun p=>o594 g u49 p u9
 have u51:=t fun p=>r206 g p u41 u43 u27 u32 u37 u13 u48 u30 u33 u31 u50
 have u52:=f fun p=>o345 g u45 u51 p
 have u53:=f fun p=>o1272 g p u29 u52 u18
 have u54:=f fun p=>o1349 g u2 p u52 u18
 have u55:=f fun p=>o1382 g u47 p u52 u46
 have u56:=t fun p=>o862 g u30 u33 u54 p
 have u57:=t fun p=>o867 g u30 u53 u55 p
 o600 g u31 u56 u57
private lemma r208 (g:Ctx):T g 7 10 13→F g 0 1 2→F g 4 9 11→F g 3 4 9→F g 6 8 10→F g 6 8 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r62 g p
 have u9:=t fun p=>r207 g p
 have u10:=f fun p=>o200 g u0 u4 p
 have u11:=f fun p=>o229 g u6 p u4
 have u12:=t fun p=>o234 g u6 a0 p
 have u13:=f fun p=>o86 g u7 u5 p
 have u14:=f fun p=>o408 g p u9 u1
 have u15:=f fun p=>o203 g u10 u11 p
 have u16:=t fun p=>o241 g u11 p a0
 have u17:=f fun p=>o591 g u12 p u8
 have u18:=f fun p=>o77 g u14 u13 p
 have u19:=f fun p=>o596 g u16 p u8
 have u20:=f fun p=>o1379 g u2 p a5 u17
 have u21:=t fun p=>o825 g u18 a2 p u19
 have u22:=f fun p=>o1095 g p u18 a2 u20
 have u23:=f fun p=>o1220 g p a3 a2 u20
 have u24:=t fun p=>o1360 g u2 u21 a4 p
 have u25:=t fun p=>o625 g a1 u3 u22 p
 have u26:=t fun p=>o619 g a1 u3 p u23
 have u27:=f fun p=>o587 g u6 u24 p
 have u28:=t fun p=>o1247 g u25 a3 a2 p
 have u29:=t fun p=>o1052 g u26 u7 p u15
 have u30:=t fun p=>o1401 g u2 u28 p u27
 o506 g u9 u29 u30
private lemma r209 (g:Ctx):F g 0 1 2→F g 10 13 14→F g 4 9 11→F g 3 4 9→F g 6 8 10→F g 6 8 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1467 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r207 g p
 have u7:=f fun p=>r208 g p a0 a2 a3 a4 a5
 have u8:=f fun p=>o198 g u0 a4 p
 have u9:=f fun p=>o86 g u5 u4 p
 have u10:=f fun p=>o408 g p u6 u1
 have u11:=f fun p=>o244 g u7 a1 p
 have u12:=f fun p=>o1358 g u2 p u8 u7
 have u13:=f fun p=>o77 g u10 u9 p
 have u14:=f fun p=>o1375 g u2 p u8 u11
 have u15:=f fun p=>o1092 g p u13 a2 u12
 have u16:=f fun p=>o1226 g p a3 a2 u14
 o624 g a0 u3 u15 u16
private lemma r210 (g:Ctx):F g 10 13 14→T g 2 5 7→F g 4 9 11→F g 6 8 10→F g 3 4 9→F g 6 8 13→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=f fun p=>o107 g a4 a2 p
 have u9:=t fun p=>r209 g p a0 a2 a4 a3 a5
 have u10:=f fun p=>o200 g u0 u3 p
 have u11:=f fun p=>o229 g u5 p u3
 have u12:=f fun p=>o106 g u8 a2 p
 have u13:=f fun p=>o298 g u9 p a1
 have u14:=f fun p=>o203 g u10 u11 p
 have u15:=t fun p=>o763 g u13 u6 u4 p
 have u16:=t fun p=>o765 g u13 u6 u4 p
 have u17:=f fun p=>o965 g p u13 u6 u4
 have u18:=t fun p=>o767 g u13 u6 p u14
 have u19:=t fun p=>o1353 g u15 u0 u3 p
 have u20:=f fun p=>o505 g u7 u18 p
 have u21:=f fun p=>o506 g u7 u18 p
 have u22:=t fun p=>o1399 g u16 u20 p u1
 have u23:=f fun p=>o1384 g u15 p u21 a0
 have u24:=f fun p=>o583 g u5 p u22
 have u25:=t fun p=>r157 g u17 u23 u19 u12 p
 o1349 g u2 u25 a3 u24
private lemma r211 (g:Ctx):T g 10 13 14→F g 3 4 9→F g 4 9 11→F g 6 8 10→False:=
 fun a0 a1 a2 a3=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=t fun p=>o282 g p u1 a0
 have u9:=f fun p=>o586 g u5 p a0
 have u10:=f fun p=>o86 g u6 u4 p
 have u11:=f fun p=>o408 g p u7 u0
 have u12:=f fun p=>o584 g u5 p u8
 have u13:=f fun p=>o1360 g u2 p a3 u9
 have u14:=f fun p=>o77 g u11 u10 p
 have u15:=f fun p=>o1349 g u2 p a3 u12
 have u16:=f fun p=>o1191 g p a1 a2 u13
 have u17:=f fun p=>o1067 g p u14 a2 u15
 o747 g u3 u17 u16 u1
private lemma r212 (g:Ctx):F g 3 4 9→F g 4 9 11→F g 6 8 13→F g 6 8 10→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1470 g p
 have u5:=t fun p=>r62 g p
 have u6:=f fun p=>o107 g a0 a1 p
 have u7:=f fun p=>r211 g p a0 a1 a3
 have u8:=f fun p=>o106 g u6 a1 p
 have u9:=f fun p=>r210 g u7 p a1 a3 a0 a2
 have u10:=f fun p=>o1026 g p u9 u4 u1
 have u11:=t fun p=>o738 g u3 u10 u8 p
 have u12:=t fun p=>o739 g u3 u10 u8 p
 have u13:=t fun p=>o1357 g u2 u11 u0 p
 have u14:=t fun p=>o1379 g u2 u12 a2 p
 o591 g u13 u14 u5
private lemma r213 (g:Ctx):F g 4 9 11→F g 6 8 10→F g 6 8 13→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=t fun p=>r207 g p
 have u9:=t fun p=>r212 g p a0 a2 a1
 have u10:=f fun p=>o164 g p u2 a0
 have u11:=f fun p=>o200 g u0 u4 p
 have u12:=f fun p=>o229 g u6 p u4
 have u13:=f fun p=>o86 g u7 u5 p
 have u14:=f fun p=>o73 g p u8 u7
 have u15:=f fun p=>o408 g p u8 u1
 have u16:=f fun p=>o1020 g p u9 u7 u5
 have u17:=f fun p=>o203 g u11 u12 p
 have u18:=f fun p=>o77 g u15 u13 p
 have u19:=f fun p=>o20 g u3 u16 p
 have u20:=t fun p=>o716 g u3 u16 p u10
 have u21:=t fun p=>o750 g u19 u14 p u17
 have u22:=t fun p=>o756 g u19 u18 a0 p
 have u23:=t fun p=>o757 g u19 u18 a0 p
 have u24:=f fun p=>o462 g u20 u21 p
 have u25:=t fun p=>o1349 g u2 u22 a1 p
 have u26:=t fun p=>o1362 g u2 u23 u24 p
 o583 g u6 u25 u26
private lemma r214 (g:Ctx):F g 2 3 4→F g 9 11 12→T g 2 5 7→F g 9 11 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1463 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1467 g p
 have u6:=t fun p=>o1468 g p
 have u7:=f fun p=>o1469 g p
 have u8:=f fun p=>o1470 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>r207 g p
 have u11:=f fun p=>o20 g u3 a0 p
 have u12:=f fun p=>o230 g u6 p u4
 have u13:=f fun p=>o86 g u7 u5 p
 have u14:=f fun p=>o366 g p u10 u1
 have u15:=f fun p=>o455 g p u10 u1
 have u16:=f fun p=>o32 g u11 u14 p
 have u17:=t fun p=>o714 g u3 a0 u15 p
 have u18:=t fun p=>o763 g u16 u7 u5 p
 have u19:=t fun p=>o764 g u16 u7 u5 p
 have u20:=t fun p=>o774 g u16 u13 p a1
 have u21:=t fun p=>o1353 g u18 u0 u4 p
 have u22:=t fun p=>o1371 g u19 u0 u4 p
 have u23:=t fun p=>o1257 g u17 u20 p u4
 have u24:=t fun p=>o1258 g u17 u20 p u12
 have u25:=f fun p=>o601 g u22 p u9
 have u26:=f fun p=>o466 g p u23 u6
 have u27:=f fun p=>o961 g p u3 a0 u26
 have u28:=f fun p=>o988 g p u27 u8 u4
 have u29:=t fun p=>o659 g p u28 a3 u25
 have u30:=t fun p=>o814 g u28 a1 p u2
 have u31:=t fun p=>o925 g u29 p u7 u5
 have u32:=f fun p=>o548 g p u21 u30
 have u33:=t fun p=>o919 g u31 a2 p u26
 have u34:=t fun p=>o719 g u3 a0 p u32
 o329 g u33 u34 u24
private lemma r215 (g:Ctx):F g 11 12 13→F g 1 2 5→F g 9 11 12→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1463 g p
 have u1:=f fun p=>o1467 g p
 have u2:=f fun p=>o1469 g p
 have u3:=t fun p=>r207 g p
 have u4:=t fun p=>o814 g p a2 a0 u0
 have u5:=t fun p=>o765 g a1 u2 u1 p
 have u6:=t fun p=>o980 g u4 a1 u2 p
 have u7:=t fun p=>o1400 g u5 p a0 u0
 o508 g u3 u6 u7
private lemma r216 (g:Ctx):T g 0 1 9→F g 4 8 11→F g 6 11 13→F g 11 13 14→T g 4 8 10→T g 3 6 8→F g 0 2 3→F g 3 6 9→F g 1 3 9→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=t fun p=>o1461 g p
 have u1:=f fun p=>o1467 g p
 have u2:=f fun p=>o1469 g p
 have u3:=t fun p=>r207 g p
 have u4:=t fun p=>o923 g a0 a6 p a7
 have u5:=t fun p=>o4 g p a8 a0
 have u6:=t fun p=>o925 g a0 p u2 u1
 have u7:=f fun p=>o330 g p u3 u0
 have u8:=f fun p=>o309 g u5 p a5
 have u9:=t fun p=>o10 g p u7 u6
 have u10:=t fun p=>o791 g u8 p a2 a3
 have u11:=f fun p=>o323 g u9 p a4
 o1040 g u4 u10 u11 a1
private lemma r217 (g:Ctx):F g 2 4 8→T g 2 5 11→F g 4 10 13→F g 11 13 14→T g 0 1 2→F g 9 14 15→T g 2 3 5→F g 4 8 11→T g 1 9 11→T g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1465 g p
 have u1:=f fun p=>o1038 g a6 p a0 a7
 have u2:=t fun p=>o979 g a8 p a0 a7
 have u3:=f fun p=>o1042 g p a9 a0 a7
 have u4:=f fun p=>o297 g a4 u2 p
 have u5:=t fun p=>o744 g u0 u3 p a5
 have u6:=f fun p=>o1086 g a1 p u4 a2
 o1211 g u5 u1 u6 a3
private lemma r218 (g:Ctx):F g 1 2 5→F g 4 10 13→F g 9 11 13→F g 6 8 10→T g 2 3 4→F g 7 10 13→F g 9 11 12→F g 6 8 12→F g 8 10 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 _a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r207 g p
 have u12:=t fun p=>r215 g p a0 a6
 have u13:=f fun p=>o198 g u0 a3 p
 have u14:=f fun p=>o230 g u7 p u5
 have u15:=t fun p=>o629 g p a0 u8 u6
 have u16:=t fun p=>o763 g a0 u8 u6 p
 have u17:=t fun p=>o764 g a0 u8 u6 p
 have u18:=t fun p=>o765 g a0 u8 u6 p
 have u19:=f fun p=>o965 g p a0 u8 u6
 have u20:=t fun p=>o772 g a0 p u9 u1
 have u21:=f fun p=>o1367 g p u12 u13 a5
 have u22:=t fun p=>o1353 g u16 u0 u5 p
 have u23:=f fun p=>o1364 g u16 p u13 a5
 have u24:=f fun p=>o1382 g u16 p a3 a8
 have u25:=t fun p=>o1371 g u17 u0 u5 p
 have u26:=t fun p=>o768 g a0 u8 p u21
 have u27:=f fun p=>o548 g p u22 u12
 have u28:=t fun p=>r157 g u19 u24 u22 p a6
 have u29:=f fun p=>o601 g u25 p u10
 have u30:=t fun p=>o151 g u11 u26 p
 have u31:=f fun p=>o509 g u11 u26 p
 have u32:=t fun p=>o1255 g u11 u26 p u5
 have u33:=t fun p=>o1256 g u11 u26 p u14
 have u34:=t fun p=>o1134 g u28 p u9 u5
 have u35:=t fun p=>o1138 g u28 p a3 u14
 have u36:=f fun p=>o522 g u30 p u12
 have u37:=f fun p=>o428 g p u32 u7
 have u38:=f fun p=>o537 g u32 u7 p
 have u39:=f fun p=>o381 g a4 p u33
 have u40:=f fun p=>o1404 g u18 p a3 u38
 have u41:=f fun p=>o1114 g p u26 u39 u27
 have u42:=f fun p=>o1117 g p u3 u39 u27
 have u43:=t fun p=>o727 g u4 p u41 u6
 have u44:=t fun p=>o64 g u43 u20 p
 have u45:=f fun p=>o315 g p u43 u34
 have u46:=f fun p=>o401 g u44 p u7
 have u47:=f fun p=>r216 g p u27 u31 u29 u33 u35 u45 u42 u19
 have u48:=t fun p=>o659 g u47 p a2 u29
 have u49:=t fun p=>o661 g u47 p u23 u2
 have u50:=t fun p=>o986 g u48 p u46 u5
 have u51:=t fun p=>o995 g u49 a0 p u36
 have u52:=t fun p=>r217 g p u51 a1 u29 u15 u40 u43 u27 u48 u28
 have u53:=f fun p=>o296 g u15 p u52
 have u54:=f fun p=>o323 g p u52 u33
 have u55:=f fun p=>o957 g p u34 u53 u37
 have u56:=f fun p=>o916 g p u50 u54 u37
 o641 g u56 u55 u41 u6
private lemma r219 (g:Ctx):T g 3 9 11→T g 1 2 8→F g 0 1 2→F g 8 10 12→F g 6 8 10→F g 7 10 13→F g 3 5 6→F g 5 6 13→F g 5 6 11→F g 2 7 8→False:=
 fun a0 _a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r207 g p
 have u7:=f fun p=>o198 g u0 a4 p
 have u8:=f fun p=>o1349 g u2 p a4 a3
 have u9:=f fun p=>o1043 g p a0 a9 u4
 have u10:=t fun p=>o612 g a2 u3 u9 p
 have u11:=t fun p=>o614 g a2 u3 u9 p
 have u12:=t fun p=>o1163 g u10 a6 a8 p
 have u13:=t fun p=>o1209 g u11 a6 a7 p
 have u14:=f fun p=>o1367 g u12 p u7 a5
 have u15:=t fun p=>o226 g p u1 u13
 have u16:=t fun p=>o709 g p u8 u14 u1
 have u17:=t fun p=>o1218 g u11 p u14 u1
 have u18:=f fun p=>o511 g u6 p u15
 have u19:=t fun p=>o940 g u16 a2 u3 p
 o1062 g u19 u17 u5 u18
private lemma r220 (g:Ctx):T g 2 4 8→F g 7 10 13→F g 0 1 2→F g 9 11 13→F g 8 10 12→F g 6 8 10→F g 3 5 6→F g 2 7 8→F g 8 10 13→T g 1 2 4→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1466 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r62 g p
 have u7:=t fun p=>r207 g p
 have u8:=f fun p=>o81 g a0 p a7
 have u9:=t fun p=>o37 g a9 a0 p
 have u10:=f fun p=>o338 g a9 a0 p
 have u11:=f fun p=>o198 g u0 a5 p
 have u12:=f fun p=>o1349 g u2 p a5 a4
 have u13:=f fun p=>o1255 g u7 p u8 u4
 have u14:=f fun p=>o1264 g u7 p u10 a4
 have u15:=f fun p=>o1274 g u7 p u10 a8
 have u16:=t fun p=>o836 g u5 u14 p u1
 have u17:=f fun p=>r219 g p u9 a2 a4 a5 a1 a6 u15 u13 a7
 have u18:=t fun p=>o1374 g u16 u0 u4 p
 have u19:=t fun p=>o879 g u17 u12 p u1
 have u20:=f fun p=>o601 g u18 p u6
 have u21:=f fun p=>o1367 g p u19 u11 a1
 have u22:=f fun p=>o1225 g p u17 a3 u20
 have u23:=f fun p=>o1070 g p u5 u13 u21
 o622 g a2 u3 u23 u22
private lemma r221 (g:Ctx):F g 11 13 14→T g 4 8 10→T g 2 5 7→F g 0 1 2→F g 3 9 12→T g 11 12 13→F g 7 10 13→F g 2 7 8→F g 9 11 13→F g 3 9 11→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
 have u0:=t fun p=>o1461 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=t fun p=>o697 g p a9 a8 a0
 have u9:=f fun p=>o1225 g p a9 a8 a0
 have u10:=f fun p=>o1048 g p u1 a7 u3
 have u11:=f fun p=>o498 g u7 u0 p
 have u12:=t fun p=>o932 g u8 p u6 u4
 have u13:=t fun p=>o622 g a3 u2 p u9
 have u14:=t fun p=>o930 g u8 a3 p u10
 have u15:=f fun p=>o1367 g p a5 u11 a6
 have u16:=t fun p=>o1069 g u13 u6 u4 p
 have u17:=t fun p=>o1071 g u13 a7 u3 p
 have u18:=t fun p=>o1070 g u13 u6 p u15
 have u19:=f fun p=>o1364 g u16 p u11 a6
 have u20:=f fun p=>o548 g p u17 a5
 have u21:=f fun p=>o599 g u17 a5 p
 have u22:=f fun p=>o509 g u7 u18 p
 have u23:=t fun p=>o1255 g u7 u18 p u3
 have u24:=f fun p=>o1251 g p a4 u19 u21
 have u25:=f fun p=>o368 g p u23 u5
 have u26:=t fun p=>o625 g a3 u2 p u24
 have u27:=t fun p=>o918 g u12 a2 p u25
 have u28:=t fun p=>o1099 g u26 p u22 a0
 have u29:=f fun p=>o311 g u27 p a1
 o968 g u14 u28 u29 u20
private lemma r222 (g:Ctx):F g 3 9 11→F g 0 1 2→T g 2 5 7→F g 7 10 13→F g 2 7 8→F g 9 11 13→F g 2 4 8→F g 9 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=t fun p=>o1468 g p
 have u5:=t fun p=>r62 g p
 have u6:=f fun p=>o136 g a0 a5 p
 have u7:=f fun p=>o134 g a0 a7 p
 have u8:=t fun p=>o631 g a1 p a4 u0
 have u9:=t fun p=>o879 g a0 a7 p u1
 have u10:=f fun p=>o230 g u4 p u3
 have u11:=f fun p=>o135 g u6 a5 p
 have u12:=t fun p=>o26 g u2 p u8
 have u13:=t fun p=>o618 g a1 u2 p u11
 have u14:=f fun p=>o363 g u12 p u4
 have u15:=t fun p=>o1050 g u13 a6 p u10
 have u16:=t fun p=>r221 g p u15 a2 a1 u7 u9 a3 a4 a5 a0
 have u17:=f fun p=>o601 g p u16 u5
 have u18:=f fun p=>o259 g p u9 u17
 have u19:=f fun p=>o1194 g p u14 u3 u17
 have u20:=f fun p=>o1071 g p a4 u3 u18
 o621 g a1 u2 u20 u19
private lemma r223 (g:Ctx):T g 10 13 14→T g 2 5 7→F g 6 8 10→F g 6 8 12→F g 9 11 13→False:=
 fun a0 a1 a2 a3 a4=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1463 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=t fun p=>r62 g p
 have u10:=t fun p=>r207 g p
 have u11:=f fun p=>o198 g u0 a2 p
 have u12:=t fun p=>o282 g p u2 a0
 have u13:=f fun p=>o230 g u7 p u5
 have u14:=f fun p=>o586 g u7 p a0
 have u15:=t fun p=>o285 g a0 u9 p
 have u16:=f fun p=>o551 g p a0 u9
 have u17:=f fun p=>o594 g p a0 u9
 have u18:=f fun p=>o330 g p u10 u1
 have u19:=f fun p=>o366 g p u10 u1
 have u20:=f fun p=>o584 g u7 p u12
 have u21:=t fun p=>o284 g u15 u9 p
 have u22:=f fun p=>o1349 g u3 p a2 u20
 have u23:=f fun p=>o588 g u7 p u21
 have u24:=t fun p=>r214 g p u22 a1 a4
 have u25:=t fun p=>r218 g p u16 a4 a2 u24 u17 u22 a3 u23
 have u26:=t fun p=>o21 g u4 p u25
 have u27:=t fun p=>o23 g u4 p u25
 have u28:=t fun p=>o32 g p u19 u25
 have u29:=t fun p=>o40 g u25 a1 p
 have u30:=f fun p=>o298 g p u25 a1
 have u31:=t fun p=>o955 g u25 a1 u4 p
 have u32:=f fun p=>o353 g u26 p u1
 have u33:=f fun p=>o1021 g u27 p u8 u6
 have u34:=f fun p=>o348 g u29 p u7
 have u35:=f fun p=>o401 g u31 p u7
 have u36:=f fun p=>o112 g u33 u6 p
 have u37:=f fun p=>r220 g p u17 u30 a4 u20 a2 u32 u34 u14 u28
 have u38:=t fun p=>o608 g u30 u4 p u36
 have u39:=t fun p=>r222 g p u30 a1 u17 u34 a4 u37 u22
 have u40:=f fun p=>o1041 g u38 p u34 u5
 have u41:=f fun p=>o1043 g p u39 u34 u5
 have u42:=t fun p=>o1138 g u39 p a2 u13
 have u43:=t fun p=>r56 g p u39
 have u44:=f fun p=>o29 g u4 u41 p
 have u45:=t fun p=>o613 g u30 u4 u41 p
 have u46:=t fun p=>o614 g u30 u4 u41 p
 have u47:=f fun p=>o1364 g u43 p u11 u17
 have u48:=t fun p=>o1189 g u45 u35 u5 p
 have u49:=t fun p=>o1207 g u46 u32 u6 p
 have u50:=t fun p=>o633 g u30 u44 p u47
 have u51:=f fun p=>o601 g u48 p u9
 have u52:=t fun p=>o1398 g u49 a3 p u2
 have u53:=t fun p=>o1214 g u46 u40 p u51
 have u54:=f fun p=>o509 g u10 p u53
 have u55:=t fun p=>o1072 g u50 u8 u54 p
 have u56:=f fun p=>o1367 g u55 p u11 u17
 have u57:=t fun p=>o709 g p u22 u56 u2
 have u58:=t fun p=>o1218 g u46 p u56 u2
 have u59:=t fun p=>o940 g u57 u30 u4 p
 have u60:=t fun p=>o941 g u57 p u8 u54
 have u61:=t fun p=>o1061 g u59 u58 u37 p
 have u62:=t fun p=>o1065 g u59 u58 u34 p
 have u63:=t fun p=>o10 g p u18 u60
 have u64:=t fun p=>o1282 g u61 u52 p u17
 have u65:=f fun p=>o538 g p u62 u52
 have u66:=f fun p=>o322 g u63 p u64
 o1019 g u38 u42 u66 u65
private lemma r224 (g:Ctx):F g 0 1 2→F g 11 12 13→T g 5 9 11→T g 4 5 8→T g 3 9 11→F g 6 8 10→F g 10 13 14→T g 5 9 10→T g 2 5 7→False:=
 fun a0 a1 _a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=t fun p=>o1462 g p
 have u3:=f fun p=>o1463 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=t fun p=>r207 g p
 have u10:=f fun p=>o515 g a3 p u2
 have u11:=f fun p=>o200 g u0 u5 p
 have u12:=f fun p=>o229 g u7 p u5
 have u13:=t fun p=>o629 g a0 p u8 u6
 have u14:=f fun p=>o203 g u11 u12 p
 have u15:=t fun p=>o21 g u4 p u13
 have u16:=t fun p=>o40 g u13 a8 p
 have u17:=f fun p=>o353 g u15 p u1
 have u18:=f fun p=>o358 g u15 p a7
 have u19:=f fun p=>o348 g u16 p u7
 have u20:=t fun p=>o1133 g a4 u17 p u14
 have u21:=f fun p=>o112 g u18 u6 p
 have u22:=f fun p=>o118 g u18 u10 p
 have u23:=f fun p=>o1043 g p a4 u19 u5
 have u24:=f fun p=>o505 g u9 u20 p
 have u25:=f fun p=>o506 g u9 u20 p
 have u26:=t fun p=>o608 g a0 u4 p u21
 have u27:=t fun p=>o610 g a0 u4 p u22
 have u28:=t fun p=>o614 g a0 u4 u23 p
 have u29:=t fun p=>o1207 g u28 u17 u6 p
 have u30:=t fun p=>o1212 g u28 p u25 a6
 have u31:=t fun p=>o1218 g u28 p a1 u3
 have u32:=t fun p=>o1397 g u29 a5 p a6
 have u33:=t fun p=>o1399 g u29 u24 p u3
 have u34:=f fun p=>o402 g u27 p u32
 have u35:=f fun p=>o517 g a3 p u32
 have u36:=f fun p=>o583 g u7 p u33
 have u37:=t fun p=>o1030 g u26 u30 p u35
 have u38:=f fun p=>o1155 g a4 p u34 u36
 have u39:=t fun p=>o41 g u13 u37 p
 have u40:=t fun p=>o709 g p u38 a1 u3
 have u41:=f fun p=>o349 g u39 p u32
 have u42:=t fun p=>o940 g u40 a0 u4 p
 o1066 g u42 u31 u41 u36
private lemma r225 (g:Ctx):F g 11 12 13→T g 3 9 11→T g 2 5 7→T g 5 9 11→T g 4 5 8→F g 6 8 10→F g 10 13 14→T g 5 9 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=t fun p=>r224 g p a0 a3 a4 a1 a5 a6 a7 a2
 have u9:=f fun p=>o200 g u0 u3 p
 have u10:=f fun p=>o229 g u5 p u3
 have u11:=f fun p=>o298 g u8 p a2
 have u12:=f fun p=>o203 g u9 u10 p
 have u13:=t fun p=>o765 g u11 u6 u4 p
 have u14:=t fun p=>r215 g a0 u11 p
 have u15:=t fun p=>o767 g u11 u6 p u12
 have u16:=t fun p=>o1349 g u2 u14 a5 p
 have u17:=f fun p=>o505 g u7 u15 p
 have u18:=f fun p=>o583 g u5 u16 p
 o1399 g u13 u17 u18 u1
private lemma r226 (g:Ctx):F g 1 2 5→T g 11 12 13→F g 11 13 14→F g 10 13 14→F g 9 11 13→T g 2 3 4→T g 3 9 11→F g 6 8 10→False:=
 fun a0 a1 _a2 a3 a4 _a5 _a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1466 g p
 have u2:=f fun p=>o1467 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1469 g p
 have u5:=t fun p=>r62 g p
 have u6:=t fun p=>r207 g p
 have u7:=f fun p=>o269 g p a1 a4
 have u8:=f fun p=>o198 g u0 a7 p
 have u9:=f fun p=>o200 g u0 u1 p
 have u10:=f fun p=>o229 g u3 p u1
 have u11:=t fun p=>o761 g a0 u4 p a7
 have u12:=t fun p=>o765 g a0 u4 u2 p
 have u13:=f fun p=>o203 g u9 u10 p
 have u14:=f fun p=>o504 g u6 u11 p
 have u15:=t fun p=>o1393 g u12 u8 p a3
 have u16:=t fun p=>o1397 g u12 a7 p a3
 have u17:=t fun p=>o767 g a0 u4 p u13
 have u18:=t fun p=>o234 g u3 u15 p
 have u19:=f fun p=>o535 g p u3 u16
 have u20:=f fun p=>o587 g u3 u16 p
 have u21:=f fun p=>o506 g u6 u17 p
 have u22:=f fun p=>o591 g u18 p u5
 have u23:=f fun p=>o1255 g u6 p u19 u1
 have u24:=t fun p=>o768 g a0 u4 u23 p
 have u25:=t fun p=>o769 g a0 u4 u23 p
 have u26:=f fun p=>o980 g p a0 u4 u23
 have u27:=f fun p=>o1386 g u24 p u14 u22
 have u28:=t fun p=>o223 g u25 a1 p
 have u29:=t fun p=>o815 g u26 u7 u27 p
 have u30:=f fun p=>o510 g u6 p u28
 have u31:=f fun p=>o1412 g p u29 u21 u20
 o770 g a0 u4 u30 u31
private lemma r227 (g:Ctx):T g 3 9 11→F g 10 13 14→F g 6 8 10→F g 11 13 14→T g 2 5 7→F g 9 11 13→T g 10 11 13→T g 4 5 8→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=t fun p=>o1461 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=t fun p=>r56 g p a0
 have u9:=f fun p=>o261 g p a6 a5
 have u10:=f fun p=>o200 g u0 u3 p
 have u11:=f fun p=>o229 g u5 p u3
 have u12:=f fun p=>o86 g u6 u4 p
 have u13:=f fun p=>o203 g u10 u11 p
 have u14:=t fun p=>o839 g u12 p u9 a1
 have u15:=t fun p=>o840 g u12 p a5 a3
 have u16:=t fun p=>r225 g p a0 a4 u15 a7 a2 a1 u14
 have u17:=f fun p=>o269 g p u16 a5
 have u18:=t fun p=>r214 g p u17 a4 a5
 have u19:=t fun p=>r226 g p u16 a3 a1 a5 u18 a0 a2
 have u20:=t fun p=>o21 g u2 p u19
 have u21:=t fun p=>o40 g u19 a4 p
 have u22:=f fun p=>o298 g p u19 a4
 have u23:=f fun p=>o353 g u20 p u1
 have u24:=f fun p=>o358 g u20 p u14
 have u25:=f fun p=>o348 g u21 p u5
 have u26:=t fun p=>o1133 g a0 u23 p u13
 have u27:=f fun p=>o112 g u24 u4 p
 have u28:=f fun p=>o1043 g p a0 u25 u3
 have u29:=f fun p=>o506 g u7 u26 p
 have u30:=t fun p=>o608 g u22 u2 p u27
 have u31:=f fun p=>o29 g u2 u28 p
 have u32:=t fun p=>o614 g u22 u2 u28 p
 have u33:=t fun p=>o615 g u22 u2 u28 p
 have u34:=f fun p=>o1384 g u8 p u29 a1
 have u35:=f fun p=>o1041 g u30 p u25 u3
 have u36:=t fun p=>o1207 g u32 u23 u4 p
 have u37:=t fun p=>o634 g u22 u31 p u34
 have u38:=t fun p=>o1214 g u32 u35 p a3
 have u39:=t fun p=>o1397 g u36 a2 p a1
 have u40:=t fun p=>o223 g u38 u16 p
 have u41:=f fun p=>o509 g u7 p u38
 have u42:=f fun p=>o587 g u5 u39 p
 have u43:=f fun p=>o510 g u7 p u40
 have u44:=t fun p=>o1072 g u37 u6 u41 p
 have u45:=t fun p=>o1208 g u32 u23 u43 p
 have u46:=f fun p=>o1387 g u44 p u29 a1
 have u47:=f fun p=>o1412 g u45 p u29 u42
 have u48:=t fun p=>o710 g p u17 u46 u47
 have u49:=t fun p=>o1239 g u33 p u46 u47
 have u50:=t fun p=>o940 g u48 u22 u2 p
 o407 g u50 u49 u16
private lemma r228 (g:Ctx):T g 6 9 14→F g 9 11 12→F g 3 9 11→F g 6 10 13→F g 0 1 2→F g 10 13 14→T g 2 3 12→F g 11 13 14→F g 6 8 10→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1463 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=t fun p=>r62 g p
 have u7:=t fun p=>r207 g p
 have u8:=f fun p=>o205 g a8 a3 p
 have u9:=t fun p=>o1397 g a0 a8 p a5
 have u10:=t fun p=>o879 g a2 a1 p u0
 have u11:=t fun p=>o236 g u4 u9 p
 have u12:=f fun p=>o535 g p u4 u9
 have u13:=f fun p=>o587 g u4 u9 p
 have u14:=f fun p=>o591 g u11 p u6
 have u15:=f fun p=>o1255 g u7 p u12 u3
 have u16:=f fun p=>o1401 g u1 p a3 u13
 have u17:=f fun p=>o1406 g a0 p a3 u13
 have u18:=t fun p=>o834 g u5 u15 p a7
 have u19:=t fun p=>o1070 g a6 u5 u15 p
 have u20:=f fun p=>o139 g a2 u16 p
 have u21:=t fun p=>o223 g u18 u10 p
 have u22:=f fun p=>o1386 g u19 p u8 u14
 have u23:=f fun p=>o140 g u20 u17 p
 have u24:=f fun p=>o510 g u7 p u21
 have u25:=t fun p=>o880 g a2 a1 u22 p
 have u26:=t fun p=>o625 g a4 u2 p u23
 have u27:=f fun p=>o1412 g p u25 a3 u13
 o1097 g u26 u5 u24 u27
private lemma r229 (g:Ctx):F g 9 11 12→F g 3 9 11→F g 6 8 10→F g 9 11 13→F g 3 5 6→F g 0 1 2→F g 10 13 14→F g 11 13 14→T g 8 11 12→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1463 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1466 g p
 have u4:=f fun p=>o1467 g p
 have u5:=t fun p=>o1468 g p
 have u6:=f fun p=>o1469 g p
 have u7:=t fun p=>r207 g p
 have u8:=f fun p=>o134 g a1 a0 p
 have u9:=f fun p=>o1221 g p a1 a3 a7
 have u10:=f fun p=>o1225 g p a1 a3 a7
 have u11:=f fun p=>o198 g u0 a2 p
 have u12:=t fun p=>o879 g a1 a0 p u1
 have u13:=f fun p=>o200 g u0 u3 p
 have u14:=f fun p=>o229 g u5 p u3
 have u15:=t fun p=>o619 g a5 u2 p u9
 have u16:=t fun p=>o622 g a5 u2 p u10
 have u17:=f fun p=>o599 g a8 u12 p
 have u18:=f fun p=>o203 g u13 u14 p
 have u19:=t fun p=>o1069 g u16 u6 u4 p
 have u20:=t fun p=>o1052 g u15 u6 p u18
 have u21:=f fun p=>o506 g u7 u20 p
 have u22:=f fun p=>r228 g p a0 a1 u21 a5 a6 u16 a7 a2
 have u23:=f fun p=>o1096 g p u6 u4 u22
 have u24:=t fun p=>o625 g a5 u2 u23 p
 have u25:=t fun p=>o1248 g u24 a4 u4 p
 have u26:=t fun p=>o1250 g u24 a1 a3 p
 have u27:=t fun p=>o1251 g u24 u8 p u17
 have u28:=t fun p=>o1414 g u25 u11 u14 p
 have u29:=t fun p=>o1365 g u19 u27 a2 p
 have u30:=t fun p=>o280 g u28 u26 p
 o587 g u5 u29 u30
private lemma r230 (g:Ctx):T g 2 5 7→F g 9 11 14→F g 6 8 10→F g 9 11 13→T g 4 5 8→F g 6 8 12→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=f fun p=>o1467 g p
 have u8:=t fun p=>o1468 g p
 have u9:=f fun p=>o1469 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r207 g p
 have u12:=f fun p=>r223 g p a0 a2 a5 a3
 have u13:=f fun p=>o198 g u0 a2 p
 have u14:=t fun p=>o903 g u0 u1 p a3
 have u15:=f fun p=>o200 g u0 u6 p
 have u16:=f fun p=>o229 g u8 p u6
 have u17:=f fun p=>o230 g u8 p u6
 have u18:=f fun p=>o86 g u9 u7 p
 have u19:=f fun p=>o73 g p u11 u9
 have u20:=f fun p=>o203 g u15 u16 p
 have u21:=f fun p=>o245 g u14 p u17
 have u22:=f fun p=>o262 g u21 a1 p
 have u23:=f fun p=>o264 g u22 u12 p
 have u24:=t fun p=>o831 g u9 u7 p u23
 have u25:=t fun p=>o1371 g u24 u0 u6 p
 have u26:=t fun p=>o1372 g u24 u13 u16 p
 have u27:=f fun p=>o601 g u25 p u10
 have u28:=f fun p=>r227 g p u12 a2 u27 a0 a3 u26 a4
 have u29:=f fun p=>o136 g u28 a3 p
 have u30:=t fun p=>o697 g p u28 a3 u27
 have u31:=t fun p=>o738 g u5 p u28 a3
 have u32:=t fun p=>o794 g p u28 a3 u27
 have u33:=f fun p=>o1225 g p u28 a3 u27
 have u34:=f fun p=>o135 g u29 a3 p
 have u35:=t fun p=>o932 g u30 p u9 u7
 have u36:=t fun p=>o67 g p u18 u31
 have u37:=t fun p=>o965 g u32 p u9 u7
 have u38:=t fun p=>o745 g u5 p u34 u27
 have u39:=t fun p=>o12 g u35 a0 p
 have u40:=f fun p=>o383 g u36 p u2
 have u41:=f fun p=>o298 g p u37 a0
 have u42:=t fun p=>o1052 g u38 u9 p u20
 have u43:=f fun p=>o326 g u39 p u8
 have u44:=t fun p=>o622 g u41 u5 p u33
 have u45:=f fun p=>o505 g u11 u42 p
 have u46:=t fun p=>o1069 g u44 u9 u7 p
 have u47:=t fun p=>o1071 g u44 u43 u6 p
 have u48:=t fun p=>r229 g p u28 a2 a3 u40 u41 u12 u27 u47
 have u49:=t fun p=>o213 g u46 u48 p
 have u50:=f fun p=>o528 g p u4 u48
 have u51:=t fun p=>o1349 g u4 u48 a2 p
 have u52:=f fun p=>o508 g u11 p u49
 have u53:=f fun p=>o583 g u8 u51 p
 have u54:=f fun p=>o585 g u8 u51 p
 have u55:=t fun p=>o834 g u9 u52 p u27
 have u56:=f fun p=>o1399 g p u45 u53 u3
 have u57:=f fun p=>o1409 g u55 p u45 u54
 have u58:=f fun p=>o1094 g p u19 u50 u56
 have u59:=f fun p=>o1250 g p u28 a3 u57
 o625 g u41 u5 u58 u59
private lemma r231 (g:Ctx):F g 2 5 7→F g 9 11 13→False:=
 fun a0 a1=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1470 g p
 have u4:=f fun p=>r101 g a0 p
 have u5:=f fun p=>o1026 g p a0 u3 u0
 have u6:=f fun p=>o1134 g p u4 u3 u2
 o738 g u1 u5 u6 a1
private lemma r232 (g:Ctx):F g 9 11 13→F g 6 8 10→T g 4 5 8→F g 6 8 12→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1466 g p
 have u3:=t fun p=>o1468 g p
 have u4:=t fun p=>r231 g p a0
 have u5:=t fun p=>o903 g u0 u1 p a0
 have u6:=f fun p=>o230 g u3 p u2
 have u7:=f fun p=>r223 g p u4 a1 a3 a0
 have u8:=t fun p=>r230 g u4 p a1 a0 a2 a3
 have u9:=t fun p=>o274 g a0 p u8
 have u10:=t fun p=>o1429 g u5 u8 u6 p
 o279 g u10 u9 u7
private lemma r233 (g:Ctx):F g 5 6 10→F g 3 11 14→T g 2 5 7→False:=
 fun a0 a1 a2=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1465 g p
 have u2:=f fun p=>o1466 g p
 have u3:=t fun p=>o1468 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o200 g u0 u2 p
 have u6:=f fun p=>o229 g u3 p u2
 have u7:=f fun p=>o203 g u5 u6 p
 have u8:=t fun p=>o767 g p u4 a0 u7
 have u9:=f fun p=>o1052 g p u4 a0 u7
 have u10:=f fun p=>o298 g p u8 a2
 o619 g u10 u1 u9 a1
private lemma r234 (g:Ctx):F g 2 3 12→F g 0 1 2→F g 9 11 14→F g 3 9 11→F g 5 6 11→F g 10 13 15→False:=
 fun a0 a1 a2 a3 a4 a5=>
 have u0:=f fun p=>o1460 g p
 have u1:=t fun p=>o1464 g p
 have u2:=f fun p=>o1465 g p
 have u3:=f fun p=>o1469 g p
 have u4:=f fun p=>o1470 g p
 have u5:=t fun p=>r207 g p
 have u6:=f fun p=>o138 g a3 a2 p
 have u7:=f fun p=>o126 g p u1 a3
 have u8:=t fun p=>o611 g a1 u2 p a3
 have u9:=t fun p=>o622 g a1 u2 a0 p
 have u10:=t fun p=>o623 g a1 u2 a0 p
 have u11:=f fun p=>o137 g u6 a2 p
 have u12:=t fun p=>o609 g a1 u2 p u7
 have u13:=t fun p=>o1026 g u8 p u4 u0
 have u14:=t fun p=>o1244 g u10 a3 a2 p
 have u15:=f fun p=>o62 g u12 p u3
 have u16:=t fun p=>r233 g p u11 u13
 have u17:=t fun p=>o1224 g u9 u15 a4 p
 have u18:=f fun p=>o506 g u5 u16 p
 o1411 g u17 u14 u18 a5
private lemma r235 (g:Ctx):F g 0 1 2→F g 3 9 11→F g 9 11 12→F g 10 13 15→F g 10 13 14→F g 11 13 14→F g 6 8 10→F g 5 6 11→F g 9 11 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
 have u0:=f fun p=>o1460 g p
 have u1:=f fun p=>o1463 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=f fun p=>o1469 g p
 have u5:=f fun p=>o1470 g p
 have u6:=t fun p=>r207 g p
 have u7:=f fun p=>o138 g a1 a8 p
 have u8:=t fun p=>r234 g p a0 a8 a1 a7 a3
 have u9:=t fun p=>o879 g a1 a2 p u1
 have u10:=t fun p=>o611 g a0 u3 p a1
 have u11:=f fun p=>o73 g p u6 u4
 have u12:=f fun p=>o137 g u7 a8 p
 have u13:=t fun p=>o1070 g u8 u4 a7 p
 have u14:=t fun p=>o1026 g u10 p u5 u0
 have u15:=f fun p=>o534 g p u13 u9
 have u16:=t fun p=>r233 g p u12 u14
 have u17:=f fun p=>o165 g p u2 u15
 have u18:=f fun p=>o506 g u6 u16 p
 have u19:=f fun p=>o1408 g u13 p u18 a3
 have u20:=f fun p=>r228 g p a2 a1 u18 a0 a4 u8 a5 a6
 have u21:=f fun p=>o1249 g p a1 a2 u19
 have u22:=f fun p=>o1094 g p u11 u17 u20
 o625 g a0 u3 u22 u21
private lemma r236 (g:Ctx):F g 3 9 11→F g 6 8 13→F g 6 8 10→T g 9 11 13→False:=
 fun a0 a1 a2 a3=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1464 g p
 have u3:=f fun p=>o1465 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r62 g p
 have u8:=t fun p=>r207 g p
 have u9:=t fun p=>r213 g p a2 a1
 have u10:=t fun p=>o215 g u2 a3 p
 have u11:=f fun p=>o578 g u2 a3 p
 have u12:=t fun p=>o1357 g u2 a3 u0 p
 have u13:=t fun p=>o1360 g u2 a3 a2 p
 have u14:=f fun p=>o433 g p u9 a3
 have u15:=t fun p=>o214 g u10 a3 p
 have u16:=f fun p=>o591 g u12 p u7
 have u17:=f fun p=>o535 g p u4 u13
 have u18:=f fun p=>o586 g u4 u13 p
 have u19:=f fun p=>o587 g u4 u13 p
 have u20:=f fun p=>o509 g u8 p u15
 have u21:=f fun p=>o1379 g u2 p a1 u16
 have u22:=f fun p=>o138 g a0 u21 p
 have u23:=t fun p=>o739 g u3 p a0 u21
 have u24:=f fun p=>o137 g u22 u21 p
 have u25:=t fun p=>o1024 g u23 p u17 u1
 have u26:=t fun p=>o1026 g u23 p u6 u1
 have u27:=t fun p=>r233 g p u24 u26
 have u28:=f fun p=>o505 g u8 u27 p
 have u29:=f fun p=>o506 g u8 u27 p
 have u30:=t fun p=>o1362 g u2 a3 u28 p
 have u31:=f fun p=>o583 g u4 p u30
 have u32:=f fun p=>o1349 g u2 p a2 u31
 have u33:=t fun p=>r235 g p a0 u32 u19 u18 u11 a2 u20 u21
 have u34:=f fun p=>o295 g u33 p u25
 have u35:=f fun p=>o298 g u33 p u26
 have u36:=t fun p=>r50 g p u34 u14 a0 u32
 have u37:=t fun p=>o768 g u35 u5 u20 p
 o1408 g u37 u36 u29 u19
private lemma r237 (g:Ctx):F g 1 2 5→F g 10 13 15→T g 6 11 13→F g 10 13 14→T g 3 9 11→T g 4 5 8→F g 6 8 10→F g 9 11 14→False:=
 fun a0 a1 a2 a3 a4 a5 a6 a7=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=f fun p=>o1466 g p
 have u3:=f fun p=>o1467 g p
 have u4:=t fun p=>o1468 g p
 have u5:=f fun p=>o1469 g p
 have u6:=f fun p=>o1470 g p
 have u7:=t fun p=>r207 g p
 have u8:=t fun p=>o904 g u0 u1 p a7
 have u9:=f fun p=>o200 g u0 u2 p
 have u10:=f fun p=>o229 g u4 p u2
 have u11:=f fun p=>o230 g u4 p u2
 have u12:=f fun p=>o86 g u5 u3 p
 have u13:=t fun p=>o772 g a0 p u6 u1
 have u14:=f fun p=>o509 g u7 p a2
 have u15:=f fun p=>o203 g u9 u10 p
 have u16:=f fun p=>o245 g u8 p u11
 have u17:=t fun p=>o775 g a0 u12 p a7
 have u18:=t fun p=>o768 g a0 u5 u14 p
 have u19:=f fun p=>o980 g p a0 u5 u14
 have u20:=t fun p=>o767 g a0 u5 p u15
 have u21:=t fun p=>o773 g a0 u12 p u16
 have u22:=f fun p=>o506 g u7 u20 p
 have u23:=t fun p=>r225 g p a4 u13 u17 a5 a6 a3 u21
 have u24:=f fun p=>o1387 g u18 p u22 a3
 have u25:=t fun p=>o223 g a2 u23 p
 have u26:=f fun p=>o495 g a4 p u23
 have u27:=f fun p=>o510 g u7 p u25
 have u28:=t fun p=>o815 g u19 u26 u24 p
 have u29:=t fun p=>o770 g a0 u5 u27 p
 o1412 g u29 u28 u22 a1
private lemma r238 (g:Ctx):T g 5 6 8→False:=
 fun a0=>
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=t fun p=>o1464 g p
 have u4:=f fun p=>o1465 g p
 have u5:=f fun p=>o1466 g p
 have u6:=f fun p=>o1467 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r207 g p
 have u12:=t fun p=>o1346 g u3 u0 u1 p
 have u13:=f fun p=>o200 g u0 u5 p
 have u14:=f fun p=>o229 g u7 p u5
 have u15:=f fun p=>o230 g u7 p u5
 have u16:=t fun p=>o146 g u11 a0 p
 have u17:=f fun p=>o498 g u11 u2 p
 have u18:=f fun p=>o502 g u11 a0 p
 have u19:=f fun p=>o503 g u11 a0 p
 have u20:=f fun p=>o504 g u11 a0 p
 have u21:=f fun p=>o203 g u13 u14 p
 have u22:=f fun p=>o245 g u12 p u15
 have u23:=t fun p=>r232 g p u18 u16 u19
 have u24:=t fun p=>o215 g u3 u23 p
 have u25:=t fun p=>o1357 g u3 u23 u0 p
 have u26:=t fun p=>o1358 g u3 u23 u17 p
 have u27:=t fun p=>o1360 g u3 u23 u18 p
 have u28:=t fun p=>r236 g p u20 u18 u23
 have u29:=t fun p=>o214 g u24 u23 p
 have u30:=f fun p=>o591 g u25 p u10
 have u31:=f fun p=>o594 g u26 p u10
 have u32:=f fun p=>o369 g p u7 u27
 have u33:=f fun p=>o587 g u7 u27 p
 have u34:=f fun p=>o365 g p u28 u23
 have u35:=f fun p=>o405 g p u28 u23
 have u36:=t fun p=>o1134 g u28 p u9 u5
 have u37:=t fun p=>r56 g p u28
 have u38:=f fun p=>o509 g u11 p u29
 have u39:=f fun p=>o1379 g u3 p u20 u30
 have u40:=f fun p=>o27 g u4 u34 p
 have u41:=t fun p=>r101 g p u36
 have u42:=f fun p=>o1383 g u37 p u20 u30
 have u43:=t fun p=>r237 g p u33 u29 u31 u28 u16 u18 u39
 have u44:=t fun p=>o742 g u4 u35 p u42
 have u45:=t fun p=>o21 g u4 p u43
 have u46:=f fun p=>o298 g p u43 u41
 have u47:=f fun p=>o46 g u45 p u34
 have u48:=f fun p=>o353 g u45 p u2
 have u49:=f fun p=>o971 g u45 p u32 u5
 have u50:=t fun p=>o614 g u46 u4 u35 p
 have u51:=t fun p=>o615 g u46 u4 u35 p
 have u52:=t fun p=>o632 g u46 u40 p u39
 have u53:=t fun p=>o1136 g u28 u47 p u22
 have u54:=t fun p=>o1133 g u28 u48 p u21
 have u55:=t fun p=>o1163 g u44 u48 u38 p
 have u56:=t fun p=>o120 g u49 p u28
 have u57:=t fun p=>o1207 g u50 u48 u6 p
 have u58:=f fun p=>o506 g u11 u54 p
 have u59:=f fun p=>o1386 g u55 p u20 u30
 have u60:=t fun p=>r224 g u46 p u56 u16 u28 u18 u31 u53 u41
 have u61:=f fun p=>o1406 g u57 p u58 u33
 have u62:=t fun p=>o223 g u29 u60 p
 have u63:=f fun p=>o454 g u52 p u60
 have u64:=t fun p=>o635 g u46 u40 p u61
 have u65:=f fun p=>o510 g u11 p u62
 have u66:=t fun p=>o1100 g u64 u8 u65 p
 have u67:=f fun p=>o1412 g u66 p u58 u33
 have u68:=t fun p=>o710 g p u63 u59 u67
 have u69:=t fun p=>o1239 g u51 p u59 u67
 have u70:=t fun p=>o940 g u68 u46 u4 p
 o407 g u70 u69 u60
private lemma r239 (g:Ctx):False:=
 have u0:=f fun p=>o1459 g p
 have u1:=f fun p=>o1460 g p
 have u2:=t fun p=>o1461 g p
 have u3:=f fun p=>o1463 g p
 have u4:=t fun p=>o1464 g p
 have u5:=f fun p=>o1465 g p
 have u6:=f fun p=>o1466 g p
 have u7:=t fun p=>o1468 g p
 have u8:=f fun p=>o1469 g p
 have u9:=f fun p=>o1470 g p
 have u10:=t fun p=>r62 g p
 have u11:=t fun p=>r207 g p
 have u12:=f fun p=>r238 g p
 have u13:=f fun p=>o197 g u0 u1 p
 have u14:=t fun p=>o1346 g u4 u0 u1 p
 have u15:=f fun p=>o200 g u0 u6 p
 have u16:=f fun p=>o230 g u7 p u6
 have u17:=f fun p=>o191 g u9 u6 p
 have u18:=t fun p=>o143 g u11 u2 p
 have u19:=f fun p=>o330 g p u11 u2
 have u20:=f fun p=>o498 g u11 u2 p
 have u21:=f fun p=>o500 g u11 u2 p
 have u22:=f fun p=>o501 g u11 u2 p
 have u23:=f fun p=>o84 g u8 u12 p
 have u24:=f fun p=>o196 g u13 u1 p
 have u25:=f fun p=>o199 g u15 u6 p
 have u26:=f fun p=>o245 g u14 p u16
 have u27:=t fun p=>o827 g u8 u12 p u16
 have u28:=f fun p=>o190 g u17 u6 p
 have u29:=t fun p=>o760 g p u8 u12 u24
 have u30:=f fun p=>o1025 g p u8 u12 u24
 have u31:=t fun p=>o829 g u8 u12 u25 p
 have u32:=f fun p=>o1051 g p u8 u12 u25
 have u33:=f fun p=>o1057 g p u8 u12 u25
 have u34:=t fun p=>o21 g u5 p u29
 have u35:=f fun p=>o29 g u5 u30 p
 have u36:=t fun p=>o736 g u5 u30 p u26
 have u37:=f fun p=>o601 g u31 p u10
 have u38:=f fun p=>o30 g u5 u32 p
 have u39:=f fun p=>o353 g u34 p u2
 have u40:=t fun p=>o780 g u35 u33 p u37
 have u41:=f fun p=>o1132 g p u39 u12 u25
 have u42:=t fun p=>o1358 g u4 u40 u20 p
 have u43:=t fun p=>o1359 g u4 u40 u21 p
 have u44:=t fun p=>o611 g p u5 u30 u41
 have u45:=t fun p=>o737 g u5 u30 u41 p
 have u46:=t fun p=>o739 g u5 u30 u41 p
 have u47:=f fun p=>r180 g u12 p u41
 have u48:=f fun p=>o594 g u42 p u10
 have u49:=f fun p=>o513 g u18 p u43
 have u50:=f fun p=>o575 g u4 u45 p
 have u51:=t fun p=>o1376 g u4 u46 u22 p
 have u52:=f fun p=>r101 g u47 p
 have u53:=t fun p=>o1431 g u14 u46 p u48
 have u54:=t fun p=>o781 g u38 p u50 u3
 have u55:=f fun p=>o514 g u18 p u51
 have u56:=f fun p=>o1149 g u36 p u52 u49
 have u57:=f fun p=>o1091 g p u53 u47 u55
 have u58:=t fun p=>o1451 g u46 u56 p u3
 have u59:=f fun p=>o574 g u27 p u58
 have u60:=t fun p=>o1076 g u54 u23 p u59
 have u61:=f fun p=>o517 g p u60 u53
 have u62:=f fun p=>o920 g u44 p u19 u61
 have u63:=f fun p=>o939 g p u19 u61 u28
 have u64:=f fun p=>o1007 g p u62 u57 u59
 o663 g u63 u64 u50 u3

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro h hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  by_contra hnc
  exact r239 ⟨h, mono_of_packet hp, hnc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4.main
