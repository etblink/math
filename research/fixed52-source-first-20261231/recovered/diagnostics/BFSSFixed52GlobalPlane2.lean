import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P2R000Range
import diagnostics.Fixed52Generated.P2R004Range
import diagnostics.Fixed52Generated.P2R008Range
import diagnostics.Fixed52Generated.P2R012Range
import diagnostics.Fixed52Generated.P2R016Range
import diagnostics.Fixed52Generated.P2R020Range
import diagnostics.Fixed52Generated.P2R024Range
import diagnostics.Fixed52Generated.P2R028Range
import diagnostics.Fixed52Generated.P2R032Range
import diagnostics.Fixed52Generated.P2R036Range
import diagnostics.Fixed52Generated.P2R040Range
import diagnostics.Fixed52Generated.P2R044Range
import diagnostics.Fixed52Generated.P2R048Range
import diagnostics.Fixed52Generated.P2R052Range
import diagnostics.Fixed52Generated.P2R056Range
import diagnostics.Fixed52Generated.P2R060Range
import diagnostics.Fixed52Generated.P2R064Range
import diagnostics.Fixed52Generated.P2R068Range
import diagnostics.Fixed52Generated.P2R072Range
import diagnostics.Fixed52Generated.P2R076Range
import diagnostics.Fixed52Generated.P2R080Range
import diagnostics.Fixed52Generated.P2R084Range
import diagnostics.Fixed52Generated.P2R088Range
import diagnostics.Fixed52Generated.P2R092Range
import diagnostics.Fixed52Generated.P2R096Range
import diagnostics.Fixed52Generated.P2R100Range
import diagnostics.Fixed52Generated.P2R104Range
import diagnostics.Fixed52Generated.P2R108Range
import diagnostics.Fixed52Generated.P2R112Range
import diagnostics.Fixed52Generated.P2R116Range
import diagnostics.Fixed52Generated.P2R120Range
import diagnostics.Fixed52Generated.P2R124Range
import diagnostics.Fixed52Generated.P2R128Range
import diagnostics.Fixed52Generated.P2R132Range
import diagnostics.Fixed52Generated.P2R136Range
import diagnostics.Fixed52Generated.P2R140Range
import diagnostics.Fixed52Generated.P2R144Range
import diagnostics.Fixed52Generated.P2R148Range
import diagnostics.Fixed52Generated.P2R152Range
import diagnostics.Fixed52Generated.P2R156Range
import diagnostics.Fixed52Generated.P2R160Range
import diagnostics.Fixed52Generated.P2R164Range
import diagnostics.Fixed52Generated.P2R168Range
import diagnostics.Fixed52Generated.P2R172Range
import diagnostics.Fixed52Generated.P2R176Range
import diagnostics.Fixed52Generated.P2R180Range
import diagnostics.Fixed52Generated.P2R184Range
import diagnostics.Fixed52Generated.P2R188Range
import diagnostics.Fixed52Generated.P2R192Range
import diagnostics.Fixed52Generated.P2R196Range
import diagnostics.Fixed52Generated.P2R200Range
import diagnostics.Fixed52Generated.P2R204Range
import diagnostics.Fixed52Generated.P2R208Range
import diagnostics.Fixed52Generated.P2R212Range
import diagnostics.Fixed52Generated.P2R216Range
import diagnostics.Fixed52Generated.P2R220Range
import diagnostics.Fixed52Generated.P2R224Range
import diagnostics.Fixed52Generated.P2R228Range
import diagnostics.Fixed52Generated.P2R232Range
import diagnostics.Fixed52Generated.P2R236Range
import diagnostics.Fixed52Generated.P2R240Range
import diagnostics.Fixed52Generated.P2R244Range
import diagnostics.Fixed52Generated.P2R248Range
import diagnostics.Fixed52Generated.P2R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane2_range0_8 : ActiveBucketRange 2 0 8 :=
  activeBucketRange_join 2 0 4 8
    FCP.BFSSFixed52Independent.Generated.P2R000.range_zero FCP.BFSSFixed52Independent.Generated.P2R004.range_zero

theorem global_plane2_range8_16 : ActiveBucketRange 2 8 16 :=
  activeBucketRange_join 2 8 12 16
    FCP.BFSSFixed52Independent.Generated.P2R008.range_zero FCP.BFSSFixed52Independent.Generated.P2R012.range_zero

theorem global_plane2_range16_24 : ActiveBucketRange 2 16 24 :=
  activeBucketRange_join 2 16 20 24
    FCP.BFSSFixed52Independent.Generated.P2R016.range_zero FCP.BFSSFixed52Independent.Generated.P2R020.range_zero

theorem global_plane2_range24_32 : ActiveBucketRange 2 24 32 :=
  activeBucketRange_join 2 24 28 32
    FCP.BFSSFixed52Independent.Generated.P2R024.range_zero FCP.BFSSFixed52Independent.Generated.P2R028.range_zero

theorem global_plane2_range32_40 : ActiveBucketRange 2 32 40 :=
  activeBucketRange_join 2 32 36 40
    FCP.BFSSFixed52Independent.Generated.P2R032.range_zero FCP.BFSSFixed52Independent.Generated.P2R036.range_zero

theorem global_plane2_range40_48 : ActiveBucketRange 2 40 48 :=
  activeBucketRange_join 2 40 44 48
    FCP.BFSSFixed52Independent.Generated.P2R040.range_zero FCP.BFSSFixed52Independent.Generated.P2R044.range_zero

theorem global_plane2_range48_56 : ActiveBucketRange 2 48 56 :=
  activeBucketRange_join 2 48 52 56
    FCP.BFSSFixed52Independent.Generated.P2R048.range_zero FCP.BFSSFixed52Independent.Generated.P2R052.range_zero

theorem global_plane2_range56_64 : ActiveBucketRange 2 56 64 :=
  activeBucketRange_join 2 56 60 64
    FCP.BFSSFixed52Independent.Generated.P2R056.range_zero FCP.BFSSFixed52Independent.Generated.P2R060.range_zero

theorem global_plane2_range64_72 : ActiveBucketRange 2 64 72 :=
  activeBucketRange_join 2 64 68 72
    FCP.BFSSFixed52Independent.Generated.P2R064.range_zero FCP.BFSSFixed52Independent.Generated.P2R068.range_zero

theorem global_plane2_range72_80 : ActiveBucketRange 2 72 80 :=
  activeBucketRange_join 2 72 76 80
    FCP.BFSSFixed52Independent.Generated.P2R072.range_zero FCP.BFSSFixed52Independent.Generated.P2R076.range_zero

theorem global_plane2_range80_88 : ActiveBucketRange 2 80 88 :=
  activeBucketRange_join 2 80 84 88
    FCP.BFSSFixed52Independent.Generated.P2R080.range_zero FCP.BFSSFixed52Independent.Generated.P2R084.range_zero

theorem global_plane2_range88_96 : ActiveBucketRange 2 88 96 :=
  activeBucketRange_join 2 88 92 96
    FCP.BFSSFixed52Independent.Generated.P2R088.range_zero FCP.BFSSFixed52Independent.Generated.P2R092.range_zero

theorem global_plane2_range96_104 : ActiveBucketRange 2 96 104 :=
  activeBucketRange_join 2 96 100 104
    FCP.BFSSFixed52Independent.Generated.P2R096.range_zero FCP.BFSSFixed52Independent.Generated.P2R100.range_zero

theorem global_plane2_range104_112 : ActiveBucketRange 2 104 112 :=
  activeBucketRange_join 2 104 108 112
    FCP.BFSSFixed52Independent.Generated.P2R104.range_zero FCP.BFSSFixed52Independent.Generated.P2R108.range_zero

theorem global_plane2_range112_120 : ActiveBucketRange 2 112 120 :=
  activeBucketRange_join 2 112 116 120
    FCP.BFSSFixed52Independent.Generated.P2R112.range_zero FCP.BFSSFixed52Independent.Generated.P2R116.range_zero

theorem global_plane2_range120_128 : ActiveBucketRange 2 120 128 :=
  activeBucketRange_join 2 120 124 128
    FCP.BFSSFixed52Independent.Generated.P2R120.range_zero FCP.BFSSFixed52Independent.Generated.P2R124.range_zero

theorem global_plane2_range128_136 : ActiveBucketRange 2 128 136 :=
  activeBucketRange_join 2 128 132 136
    FCP.BFSSFixed52Independent.Generated.P2R128.range_zero FCP.BFSSFixed52Independent.Generated.P2R132.range_zero

theorem global_plane2_range136_144 : ActiveBucketRange 2 136 144 :=
  activeBucketRange_join 2 136 140 144
    FCP.BFSSFixed52Independent.Generated.P2R136.range_zero FCP.BFSSFixed52Independent.Generated.P2R140.range_zero

theorem global_plane2_range144_152 : ActiveBucketRange 2 144 152 :=
  activeBucketRange_join 2 144 148 152
    FCP.BFSSFixed52Independent.Generated.P2R144.range_zero FCP.BFSSFixed52Independent.Generated.P2R148.range_zero

theorem global_plane2_range152_160 : ActiveBucketRange 2 152 160 :=
  activeBucketRange_join 2 152 156 160
    FCP.BFSSFixed52Independent.Generated.P2R152.range_zero FCP.BFSSFixed52Independent.Generated.P2R156.range_zero

theorem global_plane2_range160_168 : ActiveBucketRange 2 160 168 :=
  activeBucketRange_join 2 160 164 168
    FCP.BFSSFixed52Independent.Generated.P2R160.range_zero FCP.BFSSFixed52Independent.Generated.P2R164.range_zero

theorem global_plane2_range168_176 : ActiveBucketRange 2 168 176 :=
  activeBucketRange_join 2 168 172 176
    FCP.BFSSFixed52Independent.Generated.P2R168.range_zero FCP.BFSSFixed52Independent.Generated.P2R172.range_zero

theorem global_plane2_range176_184 : ActiveBucketRange 2 176 184 :=
  activeBucketRange_join 2 176 180 184
    FCP.BFSSFixed52Independent.Generated.P2R176.range_zero FCP.BFSSFixed52Independent.Generated.P2R180.range_zero

theorem global_plane2_range184_192 : ActiveBucketRange 2 184 192 :=
  activeBucketRange_join 2 184 188 192
    FCP.BFSSFixed52Independent.Generated.P2R184.range_zero FCP.BFSSFixed52Independent.Generated.P2R188.range_zero

theorem global_plane2_range192_200 : ActiveBucketRange 2 192 200 :=
  activeBucketRange_join 2 192 196 200
    FCP.BFSSFixed52Independent.Generated.P2R192.range_zero FCP.BFSSFixed52Independent.Generated.P2R196.range_zero

theorem global_plane2_range200_208 : ActiveBucketRange 2 200 208 :=
  activeBucketRange_join 2 200 204 208
    FCP.BFSSFixed52Independent.Generated.P2R200.range_zero FCP.BFSSFixed52Independent.Generated.P2R204.range_zero

theorem global_plane2_range208_216 : ActiveBucketRange 2 208 216 :=
  activeBucketRange_join 2 208 212 216
    FCP.BFSSFixed52Independent.Generated.P2R208.range_zero FCP.BFSSFixed52Independent.Generated.P2R212.range_zero

theorem global_plane2_range216_224 : ActiveBucketRange 2 216 224 :=
  activeBucketRange_join 2 216 220 224
    FCP.BFSSFixed52Independent.Generated.P2R216.range_zero FCP.BFSSFixed52Independent.Generated.P2R220.range_zero

theorem global_plane2_range224_232 : ActiveBucketRange 2 224 232 :=
  activeBucketRange_join 2 224 228 232
    FCP.BFSSFixed52Independent.Generated.P2R224.range_zero FCP.BFSSFixed52Independent.Generated.P2R228.range_zero

theorem global_plane2_range232_240 : ActiveBucketRange 2 232 240 :=
  activeBucketRange_join 2 232 236 240
    FCP.BFSSFixed52Independent.Generated.P2R232.range_zero FCP.BFSSFixed52Independent.Generated.P2R236.range_zero

theorem global_plane2_range240_248 : ActiveBucketRange 2 240 248 :=
  activeBucketRange_join 2 240 244 248
    FCP.BFSSFixed52Independent.Generated.P2R240.range_zero FCP.BFSSFixed52Independent.Generated.P2R244.range_zero

theorem global_plane2_range248_256 : ActiveBucketRange 2 248 256 :=
  activeBucketRange_join 2 248 252 256
    FCP.BFSSFixed52Independent.Generated.P2R248.range_zero FCP.BFSSFixed52Independent.Generated.P2R252.range_zero

theorem global_plane2_range0_16 : ActiveBucketRange 2 0 16 :=
  activeBucketRange_join 2 0 8 16
    global_plane2_range0_8 global_plane2_range8_16

theorem global_plane2_range16_32 : ActiveBucketRange 2 16 32 :=
  activeBucketRange_join 2 16 24 32
    global_plane2_range16_24 global_plane2_range24_32

theorem global_plane2_range32_48 : ActiveBucketRange 2 32 48 :=
  activeBucketRange_join 2 32 40 48
    global_plane2_range32_40 global_plane2_range40_48

theorem global_plane2_range48_64 : ActiveBucketRange 2 48 64 :=
  activeBucketRange_join 2 48 56 64
    global_plane2_range48_56 global_plane2_range56_64

theorem global_plane2_range64_80 : ActiveBucketRange 2 64 80 :=
  activeBucketRange_join 2 64 72 80
    global_plane2_range64_72 global_plane2_range72_80

theorem global_plane2_range80_96 : ActiveBucketRange 2 80 96 :=
  activeBucketRange_join 2 80 88 96
    global_plane2_range80_88 global_plane2_range88_96

theorem global_plane2_range96_112 : ActiveBucketRange 2 96 112 :=
  activeBucketRange_join 2 96 104 112
    global_plane2_range96_104 global_plane2_range104_112

theorem global_plane2_range112_128 : ActiveBucketRange 2 112 128 :=
  activeBucketRange_join 2 112 120 128
    global_plane2_range112_120 global_plane2_range120_128

theorem global_plane2_range128_144 : ActiveBucketRange 2 128 144 :=
  activeBucketRange_join 2 128 136 144
    global_plane2_range128_136 global_plane2_range136_144

theorem global_plane2_range144_160 : ActiveBucketRange 2 144 160 :=
  activeBucketRange_join 2 144 152 160
    global_plane2_range144_152 global_plane2_range152_160

theorem global_plane2_range160_176 : ActiveBucketRange 2 160 176 :=
  activeBucketRange_join 2 160 168 176
    global_plane2_range160_168 global_plane2_range168_176

theorem global_plane2_range176_192 : ActiveBucketRange 2 176 192 :=
  activeBucketRange_join 2 176 184 192
    global_plane2_range176_184 global_plane2_range184_192

theorem global_plane2_range192_208 : ActiveBucketRange 2 192 208 :=
  activeBucketRange_join 2 192 200 208
    global_plane2_range192_200 global_plane2_range200_208

theorem global_plane2_range208_224 : ActiveBucketRange 2 208 224 :=
  activeBucketRange_join 2 208 216 224
    global_plane2_range208_216 global_plane2_range216_224

theorem global_plane2_range224_240 : ActiveBucketRange 2 224 240 :=
  activeBucketRange_join 2 224 232 240
    global_plane2_range224_232 global_plane2_range232_240

theorem global_plane2_range240_256 : ActiveBucketRange 2 240 256 :=
  activeBucketRange_join 2 240 248 256
    global_plane2_range240_248 global_plane2_range248_256

theorem global_plane2_range0_32 : ActiveBucketRange 2 0 32 :=
  activeBucketRange_join 2 0 16 32
    global_plane2_range0_16 global_plane2_range16_32

theorem global_plane2_range32_64 : ActiveBucketRange 2 32 64 :=
  activeBucketRange_join 2 32 48 64
    global_plane2_range32_48 global_plane2_range48_64

theorem global_plane2_range64_96 : ActiveBucketRange 2 64 96 :=
  activeBucketRange_join 2 64 80 96
    global_plane2_range64_80 global_plane2_range80_96

theorem global_plane2_range96_128 : ActiveBucketRange 2 96 128 :=
  activeBucketRange_join 2 96 112 128
    global_plane2_range96_112 global_plane2_range112_128

theorem global_plane2_range128_160 : ActiveBucketRange 2 128 160 :=
  activeBucketRange_join 2 128 144 160
    global_plane2_range128_144 global_plane2_range144_160

theorem global_plane2_range160_192 : ActiveBucketRange 2 160 192 :=
  activeBucketRange_join 2 160 176 192
    global_plane2_range160_176 global_plane2_range176_192

theorem global_plane2_range192_224 : ActiveBucketRange 2 192 224 :=
  activeBucketRange_join 2 192 208 224
    global_plane2_range192_208 global_plane2_range208_224

theorem global_plane2_range224_256 : ActiveBucketRange 2 224 256 :=
  activeBucketRange_join 2 224 240 256
    global_plane2_range224_240 global_plane2_range240_256

theorem global_plane2_range0_64 : ActiveBucketRange 2 0 64 :=
  activeBucketRange_join 2 0 32 64
    global_plane2_range0_32 global_plane2_range32_64

theorem global_plane2_range64_128 : ActiveBucketRange 2 64 128 :=
  activeBucketRange_join 2 64 96 128
    global_plane2_range64_96 global_plane2_range96_128

theorem global_plane2_range128_192 : ActiveBucketRange 2 128 192 :=
  activeBucketRange_join 2 128 160 192
    global_plane2_range128_160 global_plane2_range160_192

theorem global_plane2_range192_256 : ActiveBucketRange 2 192 256 :=
  activeBucketRange_join 2 192 224 256
    global_plane2_range192_224 global_plane2_range224_256

theorem global_plane2_range0_128 : ActiveBucketRange 2 0 128 :=
  activeBucketRange_join 2 0 64 128
    global_plane2_range0_64 global_plane2_range64_128

theorem global_plane2_range128_256 : ActiveBucketRange 2 128 256 :=
  activeBucketRange_join 2 128 192 256
    global_plane2_range128_192 global_plane2_range192_256

theorem global_plane2_range0_256 : ActiveBucketRange 2 0 256 :=
  activeBucketRange_join 2 0 128 256
    global_plane2_range0_128 global_plane2_range128_256

#print axioms global_plane2_range0_256

end
end FCP.BFSSFixed52Independent
