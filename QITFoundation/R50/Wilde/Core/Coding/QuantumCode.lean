import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Coding.TensorPower

/-! # Quantum codes and their overall channels

Ported from the Wilde formalization (Apache-2.0). A quantum code encodes a protected system into
an n-use channel block and decodes back (Wilde, Quantum Information Theory, Part V).
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap Wilde.Core

variable {S : QSystem}

/-- A quantum code of block length `n` protecting `Q`, with channel encoder and decoder. -/
structure QuantumCode (E : State S → State S) (hE : IsChannel E) (n : ℕ) (Q : QSystem) where
  /-- Alice's encoding channel into the n-use block. -/
  encoder : State Q → State (S.tensorPow n)
  /-- The encoder is a channel. -/
  encoderChannel : IsChannelTo encoder
  /-- Bob's decoding channel back to the protected system. -/
  decoder : State (S.tensorPow n) → State Q
  /-- The decoder is a channel. -/
  decoderChannel : IsChannelTo decoder

variable {E : State S → State S} {hE : IsChannel E} {n : ℕ} {Q : QSystem}

/-- Encode, transmit through n channel uses, and decode. -/
noncomputable def QuantumCode.overall (c : QuantumCode E hE n Q) : State Q → State Q :=
  fun ρ => c.decoder (blockChannel E hE n (c.encoder ρ))

/-- The composition of encoding, block transmission, and decoding is a channel. -/
theorem QuantumCode.isChannel_overall (c : QuantumCode E hE n Q) : IsChannel c.overall := by
  have h1 : IsChannelTo (fun ρ : State Q => blockChannel E hE n (c.encoder ρ)) :=
    IsChannelTo.comp (f := c.encoder) (g := blockChannel E hE n) c.encoderChannel
      (isChannelTo_of_isChannel (isChannel_blockChannel hE n))
  exact isChannel_of_isChannelTo
    (IsChannelTo.comp (f := fun ρ : State Q => blockChannel E hE n (c.encoder ρ))
      (g := c.decoder) h1 c.decoderChannel)

end Wilde.Core.Coding
