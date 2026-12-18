import Mathlib

namespace OMA.S_mo_402907

/--
https://mathoverflow.net/questions/402907

The follow-up asks for a continuous deformation of the regular dodecahedron
into the great stellated dodecahedron with edges of positive length, faces
of affine dimension two, and the whole vertex configuration of affine
dimension three throughout. This keeps the common twenty labelled vertices,
thirty edges and twelve cyclic pentagonal faces.

The endpoint coordinates are the algebraically conjugate configurations in
Coolsaet and Schein, Some New Symmetric Equilateral Embeddings of Platonic
and Archimedean Polyhedra, sections 4 and 6. We rescale to cube vertices of
coordinate magnitude one and express all points in the invertible linear
coordinates x minus y, y minus z, and the mean of x, y and z.
Affine dimensions are expressed by homogeneous minors. Nonincident faces
may intersect, including at the stellated endpoint.

The theorem answers the follow-up affirmatively. The follow-up had no
posted answer when checked. In a comment Yoav Kallus suggested that the
deformation might be impossible. In his answer to the preceding question,
Henry Segerman credits Saul Schleimer as a collaborator on a construction
that passes through a fully planar configuration.
Credit: @mjkang-estrella
-/
def vertexCoords {R : Type*} [Ring R] (g : R) : Fin 20 → Fin 3 → R :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1], ![0, g, g - 1], ![0, g, 1 - g], ![0, -g, g - 1], ![0, -g, 1 - g], ![g, g - 1, 0], ![g, 1 - g, 0], ![-g, g - 1, 0], ![-g, 1 - g, 0], ![g - 1, 0, g], ![1 - g, 0, g], ![g - 1, 0, -g], ![1 - g, 0, -g]]

def viewCoords {R : Type*} [Ring R] (third : R) (p : Fin 3 → R) : Fin 3 → R :=
  ![p 0 - p 1, p 1 - p 2, third * (p 0 + p 1 + p 2)]

def edges : Fin 30 → Fin 2 → Fin 20 :=
  ![![0, 8], ![0, 12], ![0, 16], ![1, 9], ![1, 12], ![1, 18], ![2, 10], ![2, 13], ![2, 16], ![3, 11], ![3, 13], ![3, 18], ![4, 8], ![4, 14], ![4, 17], ![5, 9], ![5, 14], ![5, 19], ![6, 10], ![6, 15], ![6, 17], ![7, 11], ![7, 15], ![7, 19], ![8, 9], ![10, 11], ![12, 13], ![14, 15], ![16, 17], ![18, 19]]

def faces : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 8, 4, 17, 16], ![0, 8, 9, 1, 12], ![0, 12, 13, 2, 16], ![1, 9, 5, 19, 18], ![1, 12, 13, 3, 18], ![2, 10, 6, 17, 16], ![2, 10, 11, 3, 13], ![3, 11, 7, 19, 18], ![4, 8, 9, 5, 14], ![4, 14, 15, 6, 17], ![5, 14, 15, 7, 19], ![6, 10, 11, 7, 15]]

abbrev Configuration := Fin 20 → Fin 3 → ℝ

def homog (p : Configuration) (i : Fin 20) : Fin 4 → ℝ :=
  Fin.cases 1 (p i)

def minor {R : Type*} [CommRing R] {n : ℕ} (p : Fin 20 → Fin 4 → R)
    (verts : Fin n → Fin 20) (axes : Fin n → Fin 4) : R :=
  Matrix.det (Matrix.of fun i j => p (verts i) (axes j))

def valid : Set Configuration :=
  {p | (∀ e : Fin 30, p (edges e 0) ≠ p (edges e 1)) ∧
    (∀ f : Fin 12,
      (∀ skip : Fin 5, minor (homog p) (faces f ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog p) (faces f ∘ verts) axes ≠ 0) ∧
    ∃ verts : Fin 4 → Fin 20, minor (homog p) verts id ≠ 0}

noncomputable def golden : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def endpoint (g : ℝ) : Configuration :=
  fun i => viewCoords (1 / 3) (vertexCoords g i)

theorem main : JoinedIn valid (endpoint golden) (endpoint (1 - golden)) := by
  sorry

end OMA.S_mo_402907
