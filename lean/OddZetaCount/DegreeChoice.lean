import OddZetaCount.RankWindow

/-!
# One degree for both the lattice and nonvanishing arguments

The half-degree D plays two roles. It leaves a kernel of dimension at
least p - 3 B R, and the full degree 2 D permits all the required shifts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace OddZetaCount.Round50

theorem degree_choice {s n B Z u a τ : ℕ} (hs : 3 ≤ s) (hn : 0 < n) (hn' : Even n)
    (hu : 0 < u) (hu' : u ≤ B) (ha : 0 < a) (hat : a ≤ τ) (hua : 8*a ≤ u)
    (hb : 16*B*(1+2*τ) ≤ s) (hz : Z ≤ 4*u*B) :
    let R := n + 2*(τ*n)
    let F := (τ*n+n/2)*Z
    let p := a*n*s
    3*B*R ≤ p ∧ ∃ D : ℕ, F ≤ u*D ∧ u*D ≤ F+s*τ*n ∧ F < u*(D+1) ∧
      2*D+2 ≤ (n+1)*s ∧ 2*D/n+1 ≤ s ∧ D ≤ n*s ∧
      u*(2*D)+2*(3*B*R) ≤ Z*R+2*p ∧
      ∀ m : ℕ, u*(D+1)-F ≤ m → p-m ≤ 3*B*R := by
  intro R F p
  have hn₂ : 2*(n/2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn')
  have hF : 2*F = Z*R := by
    unfold R F
    rw [← mul_assoc, mul_add, hn₂]; ring
  have hr : 0 < R := by unfold R; omega
  have hbr : 16*B*R ≤ n*s := by
    have h := Nat.mul_le_mul_left n hb
    unfold R
    linarith only [h]
  have huR : u ≤ B*R := hu'.trans (Nat.le_mul_of_pos_right _ hr)
  have hp : n*s ≤ p := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n ha)
  have hp' : 3*B*R+u ≤ p := by
    linarith only [huR,hbr,hp,Nat.zero_le (B*R)]
  have huZ : 4*(Z*R) ≤ u*(n*s) := by
    linarith only [Nat.mul_le_mul_left u hbr, Nat.mul_le_mul_right R hz]
  have hup : 8*p ≤ u*(n*s) := by
    unfold p
    linarith only [Nat.mul_le_mul_right (n*s) hua]
  have huNs := Nat.mul_pos hu (Nat.mul_pos hn (show 0 < s by omega))
  have hh := window_degree_spec (F := F) hu hu' hr hp'
  dsimp only at hh
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := hh
  let D := windowDegree F p u B R / 2
  have hD : windowDegree F p u B R = 2*D := (Nat.mul_div_cancel' (even_iff_two_dvd.mp he)).symm
  change F + p < u*(D+1) + 3*B*R at h₃
  rw [hD, show u*(2*D) = 2*(u*D) by ring] at h₁ h₂
  have hd : 2*D < n*s := by
    suffices u*(2*D) < u*(n*s) from Nat.lt_of_mul_lt_mul_left this
    linarith only [h₂,hF,huZ,hup,huNs,Nat.zero_le (B*R)]
  have hf : F ≤ u*D := by omega
  refine ⟨by omega, D, hf, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · have hpt : p ≤ s*τ*n := by
      unfold p
      linarith only [Nat.mul_le_mul_right (n*s) hat]
    omega
  · rw [mul_add, mul_one]; omega
  · rw [add_mul, one_mul]; omega
  · exact (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm s n])
  · rw [show u*(2*D) = 2*(u*D) by ring]; omega
  · intro m hm; omega

end OddZetaCount.Round50
