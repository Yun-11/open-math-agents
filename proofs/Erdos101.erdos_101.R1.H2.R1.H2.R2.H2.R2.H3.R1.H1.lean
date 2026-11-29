import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R1.H1 := by
  intro X Y B hB
  classical
  set g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun p => line[ℝ, p.1, p.2] with hg
  have hsub : B ⊆ (X ×ˢ Y).image g := by
    intro L hL
    obtain ⟨x, hx, y, hy, hxy⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  calc B.card ≤ ((X ×ˢ Y).image g).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y
