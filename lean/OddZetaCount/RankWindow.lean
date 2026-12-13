import OddZetaCount.ClippedProof

/-!
# Rank loss and the sliding window

Put R = n + 2L, F = ZR/2 and p = Hs. The slack 3BR absorbs the
one extra lost rank, the shortened root intervals, and the finite
shift orders. The retained dimension is at least p − 3BR.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace OddZetaCount.Round50

def windowDegree (F p u B R : ℕ) := 2*((F + p - 3*B*R)/u)

lemma window_degree_spec {F p u B R : ℕ} (hu : 0 < u) (huB : u ≤ B)
    (hr : 0 < R) (hp : 3*B*R + u ≤ p) :
    let D := windowDegree F p u B R
    Even D ∧ 2*F ≤ u*D ∧ u*D + 2*(3*B*R) ≤ 2*F + 2*p ∧
      F + p < u*(D/2+1) + 3*B*R ∧ u*(D/2+1) ≤ F + p := by
  intro D
  let h := (F+p-3*B*R)/u
  have hh : D = 2*h := rfl
  have hq : D/2 = h := by omega
  have h₁ : u*h ≤ F+p-3*B*R := Nat.mul_div_le _ _
  have h₂ : F+p-3*B*R < u*h+u := by
    have hd := Nat.div_add_mod (F+p-3*B*R) u
    have hn := Nat.mod_lt (F+p-3*B*R) hu
    unfold h
    omega
  have h₃ : B ≤ B*R := Nat.le_mul_of_pos_right _ hr
  have hd : u*D = 2*(u*h) := by rw [hh]; ring
  have hs : u ≤ 3*B*R := by rw [mul_assoc]; omega
  refine ⟨⟨h, by omega⟩, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hq, mul_add, mul_one]
    omega
  · rw [hq, mul_add, mul_one]
    omega

/-- Clearing the slope denominator retains the exact extra unit in the
rank-loss bound. -/
lemma active_inequality {Z J u k : ℕ} (hu : 0 < u)
    (hl : (Z:ℝ) - J ≤ Z / (u:ℝ) * ((u:ℝ) - k + 1)) :
    k * Z ≤ u * J + Z := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hu'] at hl
  have h : (k:ℝ)*Z ≤ (u:ℝ)*J + Z := by linarith only [hl]
  exact_mod_cast h

theorem rank_window {s H n L u k Z J B D : ℕ}
    (hu : 0 < u) (huB : u ≤ B) (hk : k ≤ u) (hH : k ≤ H)
    (hn : 4*s+3*Z ≤ n) (hz : Z ≤ 4*u*B) (hj : J ≤ Z)
    (ha : k*Z ≤ u*J + Z) (hp : 3*B*(n+2*L) ≤ H*s)
    (hd : u*D + 2*(3*B*(n+2*L)) ≤ Z*(n+2*L) + 2*(H*s)) :
    k*D - J*(n+2*L-k) + k*(2*s+2*Z) ≤ 2*s*(H-k) := by
  let R := n + 2*L
  have hh : 4*s+3*Z ≤ R := hn.trans (by unfold R; omega)
  have hs : k*(4*s+3*Z) ≤ B*R := Nat.mul_le_mul (hk.trans huB) hh
  have hδ : 3*B*R ≤ H*s := hp
  have h₁ : u*(k*D) + 2*(u*(3*B*R)) ≤ (u*J+Z)*R + 2*(u*(H*s)) := by
    have hc : k*(H*s) + u*(3*B*R) ≤ u*(H*s) + k*(3*B*R) := by
      have hv := Nat.mul_le_mul_left (u-k) hδ
      rw [Nat.sub_mul, Nat.sub_mul] at hv
      have := Nat.mul_le_mul_right (3*B*R) hk
      have := Nat.mul_le_mul_right (H*s) hk
      omega
    have ha' := Nat.mul_le_mul_right R ha
    have hd' : k*(u*D + 2*(3*B*R)) ≤ k*(Z*R + 2*(H*s)) := Nat.mul_le_mul_left k hd
    linarith only [hc, ha', hd']
  have h₂ : k*(4*s+3*Z) ≤ 2*(H*s) := by
    have h : B*R ≤ H*s := by rw [mul_assoc] at hδ; omega
    omega
  have h₃ : k*D + J*k + k*(4*s+2*Z) ≤ J*R + 2*(H*s) := by
    apply Nat.le_of_mul_le_mul_left _ hu
    have h₄ := Nat.mul_le_mul_right R hz
    have h₅ := Nat.mul_le_mul_left u hs
    have h₆ := Nat.mul_le_mul_left (u*k) hj
    have h₇ := Nat.zero_le (u*B*R)
    linarith only [h₁, h₄, h₅, h₆, h₇]
  have h₄ : k*(2*s+2*Z)+2*s*k ≤ 2*s*H := by
    linarith only [h₂, Nat.zero_le (k*Z)]
  have h₅ : k*D + J*k + (k*(2*s+2*Z)+2*s*k) ≤ J*R + 2*s*H := by
    linarith only [h₃]
  change k*D - J*(R-k) + k*(2*s+2*Z) ≤ _
  rw [Nat.mul_sub, Nat.mul_sub]
  have := Nat.mul_le_mul_left (2*s) hH
  omega

end OddZetaCount.Round50
