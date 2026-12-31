import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P0R000Range
import diagnostics.Fixed52Generated.P0R004Range
import diagnostics.Fixed52Generated.P0R008Range
import diagnostics.Fixed52Generated.P0R012Range
import diagnostics.Fixed52Generated.P0R016Range
import diagnostics.Fixed52Generated.P0R020Range
import diagnostics.Fixed52Generated.P0R024Range
import diagnostics.Fixed52Generated.P0R028Range
import diagnostics.Fixed52Generated.P0R032Range
import diagnostics.Fixed52Generated.P0R036Range
import diagnostics.Fixed52Generated.P0R040Range
import diagnostics.Fixed52Generated.P0R044Range
import diagnostics.Fixed52Generated.P0R048Range
import diagnostics.Fixed52Generated.P0R052Range
import diagnostics.Fixed52Generated.P0R056Range
import diagnostics.Fixed52Generated.P0R060Range
import diagnostics.Fixed52Generated.P0R064Range
import diagnostics.Fixed52Generated.P0R068Range
import diagnostics.Fixed52Generated.P0R072Range
import diagnostics.Fixed52Generated.P0R076Range
import diagnostics.Fixed52Generated.P0R080Range
import diagnostics.Fixed52Generated.P0R084Range
import diagnostics.Fixed52Generated.P0R088Range
import diagnostics.Fixed52Generated.P0R092Range
import diagnostics.Fixed52Generated.P0R096Range
import diagnostics.Fixed52Generated.P0R100Range
import diagnostics.Fixed52Generated.P0R104Range
import diagnostics.Fixed52Generated.P0R108Range
import diagnostics.Fixed52Generated.P0R112Range
import diagnostics.Fixed52Generated.P0R116Range
import diagnostics.Fixed52Generated.P0R120Range
import diagnostics.Fixed52Generated.P0R124Range
import diagnostics.Fixed52Generated.P0R128Range
import diagnostics.Fixed52Generated.P0R132Range
import diagnostics.Fixed52Generated.P0R136Range
import diagnostics.Fixed52Generated.P0R140Range
import diagnostics.Fixed52Generated.P0R144Range
import diagnostics.Fixed52Generated.P0R148Range
import diagnostics.Fixed52Generated.P0R152Range
import diagnostics.Fixed52Generated.P0R156Range
import diagnostics.Fixed52Generated.P0R160Range
import diagnostics.Fixed52Generated.P0R164Range
import diagnostics.Fixed52Generated.P0R168Range
import diagnostics.Fixed52Generated.P0R172Range
import diagnostics.Fixed52Generated.P0R176Range
import diagnostics.Fixed52Generated.P0R180Range
import diagnostics.Fixed52Generated.P0R184Range
import diagnostics.Fixed52Generated.P0R188Range
import diagnostics.Fixed52Generated.P0R192Range
import diagnostics.Fixed52Generated.P0R196Range
import diagnostics.Fixed52Generated.P0R200Range
import diagnostics.Fixed52Generated.P0R204Range
import diagnostics.Fixed52Generated.P0R208Range
import diagnostics.Fixed52Generated.P0R212Range
import diagnostics.Fixed52Generated.P0R216Range
import diagnostics.Fixed52Generated.P0R220Range
import diagnostics.Fixed52Generated.P0R224Range
import diagnostics.Fixed52Generated.P0R228Range
import diagnostics.Fixed52Generated.P0R232Range
import diagnostics.Fixed52Generated.P0R236Range
import diagnostics.Fixed52Generated.P0R240Range
import diagnostics.Fixed52Generated.P0R244Range
import diagnostics.Fixed52Generated.P0R248Range
import diagnostics.Fixed52Generated.P0R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane0_range0_8 : ActiveBucketRange 0 0 8 :=
  activeBucketRange_join 0 0 4 8
    FCP.BFSSFixed52Independent.Generated.P0R000.range_zero FCP.BFSSFixed52Independent.Generated.P0R004.range_zero

theorem global_plane0_range8_16 : ActiveBucketRange 0 8 16 :=
  activeBucketRange_join 0 8 12 16
    FCP.BFSSFixed52Independent.Generated.P0R008.range_zero FCP.BFSSFixed52Independent.Generated.P0R012.range_zero

theorem global_plane0_range16_24 : ActiveBucketRange 0 16 24 :=
  activeBucketRange_join 0 16 20 24
    FCP.BFSSFixed52Independent.Generated.P0R016.range_zero FCP.BFSSFixed52Independent.Generated.P0R020.range_zero

theorem global_plane0_range24_32 : ActiveBucketRange 0 24 32 :=
  activeBucketRange_join 0 24 28 32
    FCP.BFSSFixed52Independent.Generated.P0R024.range_zero FCP.BFSSFixed52Independent.Generated.P0R028.range_zero

theorem global_plane0_range32_40 : ActiveBucketRange 0 32 40 :=
  activeBucketRange_join 0 32 36 40
    FCP.BFSSFixed52Independent.Generated.P0R032.range_zero FCP.BFSSFixed52Independent.Generated.P0R036.range_zero

theorem global_plane0_range40_48 : ActiveBucketRange 0 40 48 :=
  activeBucketRange_join 0 40 44 48
    FCP.BFSSFixed52Independent.Generated.P0R040.range_zero FCP.BFSSFixed52Independent.Generated.P0R044.range_zero

theorem global_plane0_range48_56 : ActiveBucketRange 0 48 56 :=
  activeBucketRange_join 0 48 52 56
    FCP.BFSSFixed52Independent.Generated.P0R048.range_zero FCP.BFSSFixed52Independent.Generated.P0R052.range_zero

theorem global_plane0_range56_64 : ActiveBucketRange 0 56 64 :=
  activeBucketRange_join 0 56 60 64
    FCP.BFSSFixed52Independent.Generated.P0R056.range_zero FCP.BFSSFixed52Independent.Generated.P0R060.range_zero

theorem global_plane0_range64_72 : ActiveBucketRange 0 64 72 :=
  activeBucketRange_join 0 64 68 72
    FCP.BFSSFixed52Independent.Generated.P0R064.range_zero FCP.BFSSFixed52Independent.Generated.P0R068.range_zero

theorem global_plane0_range72_80 : ActiveBucketRange 0 72 80 :=
  activeBucketRange_join 0 72 76 80
    FCP.BFSSFixed52Independent.Generated.P0R072.range_zero FCP.BFSSFixed52Independent.Generated.P0R076.range_zero

theorem global_plane0_range80_88 : ActiveBucketRange 0 80 88 :=
  activeBucketRange_join 0 80 84 88
    FCP.BFSSFixed52Independent.Generated.P0R080.range_zero FCP.BFSSFixed52Independent.Generated.P0R084.range_zero

theorem global_plane0_range88_96 : ActiveBucketRange 0 88 96 :=
  activeBucketRange_join 0 88 92 96
    FCP.BFSSFixed52Independent.Generated.P0R088.range_zero FCP.BFSSFixed52Independent.Generated.P0R092.range_zero

theorem global_plane0_range96_104 : ActiveBucketRange 0 96 104 :=
  activeBucketRange_join 0 96 100 104
    FCP.BFSSFixed52Independent.Generated.P0R096.range_zero FCP.BFSSFixed52Independent.Generated.P0R100.range_zero

theorem global_plane0_range104_112 : ActiveBucketRange 0 104 112 :=
  activeBucketRange_join 0 104 108 112
    FCP.BFSSFixed52Independent.Generated.P0R104.range_zero FCP.BFSSFixed52Independent.Generated.P0R108.range_zero

theorem global_plane0_range112_120 : ActiveBucketRange 0 112 120 :=
  activeBucketRange_join 0 112 116 120
    FCP.BFSSFixed52Independent.Generated.P0R112.range_zero FCP.BFSSFixed52Independent.Generated.P0R116.range_zero

theorem global_plane0_range120_128 : ActiveBucketRange 0 120 128 :=
  activeBucketRange_join 0 120 124 128
    FCP.BFSSFixed52Independent.Generated.P0R120.range_zero FCP.BFSSFixed52Independent.Generated.P0R124.range_zero

theorem global_plane0_range128_136 : ActiveBucketRange 0 128 136 :=
  activeBucketRange_join 0 128 132 136
    FCP.BFSSFixed52Independent.Generated.P0R128.range_zero FCP.BFSSFixed52Independent.Generated.P0R132.range_zero

theorem global_plane0_range136_144 : ActiveBucketRange 0 136 144 :=
  activeBucketRange_join 0 136 140 144
    FCP.BFSSFixed52Independent.Generated.P0R136.range_zero FCP.BFSSFixed52Independent.Generated.P0R140.range_zero

theorem global_plane0_range144_152 : ActiveBucketRange 0 144 152 :=
  activeBucketRange_join 0 144 148 152
    FCP.BFSSFixed52Independent.Generated.P0R144.range_zero FCP.BFSSFixed52Independent.Generated.P0R148.range_zero

theorem global_plane0_range152_160 : ActiveBucketRange 0 152 160 :=
  activeBucketRange_join 0 152 156 160
    FCP.BFSSFixed52Independent.Generated.P0R152.range_zero FCP.BFSSFixed52Independent.Generated.P0R156.range_zero

theorem global_plane0_range160_168 : ActiveBucketRange 0 160 168 :=
  activeBucketRange_join 0 160 164 168
    FCP.BFSSFixed52Independent.Generated.P0R160.range_zero FCP.BFSSFixed52Independent.Generated.P0R164.range_zero

theorem global_plane0_range168_176 : ActiveBucketRange 0 168 176 :=
  activeBucketRange_join 0 168 172 176
    FCP.BFSSFixed52Independent.Generated.P0R168.range_zero FCP.BFSSFixed52Independent.Generated.P0R172.range_zero

theorem global_plane0_range176_184 : ActiveBucketRange 0 176 184 :=
  activeBucketRange_join 0 176 180 184
    FCP.BFSSFixed52Independent.Generated.P0R176.range_zero FCP.BFSSFixed52Independent.Generated.P0R180.range_zero

theorem global_plane0_range184_192 : ActiveBucketRange 0 184 192 :=
  activeBucketRange_join 0 184 188 192
    FCP.BFSSFixed52Independent.Generated.P0R184.range_zero FCP.BFSSFixed52Independent.Generated.P0R188.range_zero

theorem global_plane0_range192_200 : ActiveBucketRange 0 192 200 :=
  activeBucketRange_join 0 192 196 200
    FCP.BFSSFixed52Independent.Generated.P0R192.range_zero FCP.BFSSFixed52Independent.Generated.P0R196.range_zero

theorem global_plane0_range200_208 : ActiveBucketRange 0 200 208 :=
  activeBucketRange_join 0 200 204 208
    FCP.BFSSFixed52Independent.Generated.P0R200.range_zero FCP.BFSSFixed52Independent.Generated.P0R204.range_zero

theorem global_plane0_range208_216 : ActiveBucketRange 0 208 216 :=
  activeBucketRange_join 0 208 212 216
    FCP.BFSSFixed52Independent.Generated.P0R208.range_zero FCP.BFSSFixed52Independent.Generated.P0R212.range_zero

theorem global_plane0_range216_224 : ActiveBucketRange 0 216 224 :=
  activeBucketRange_join 0 216 220 224
    FCP.BFSSFixed52Independent.Generated.P0R216.range_zero FCP.BFSSFixed52Independent.Generated.P0R220.range_zero

theorem global_plane0_range224_232 : ActiveBucketRange 0 224 232 :=
  activeBucketRange_join 0 224 228 232
    FCP.BFSSFixed52Independent.Generated.P0R224.range_zero FCP.BFSSFixed52Independent.Generated.P0R228.range_zero

theorem global_plane0_range232_240 : ActiveBucketRange 0 232 240 :=
  activeBucketRange_join 0 232 236 240
    FCP.BFSSFixed52Independent.Generated.P0R232.range_zero FCP.BFSSFixed52Independent.Generated.P0R236.range_zero

theorem global_plane0_range240_248 : ActiveBucketRange 0 240 248 :=
  activeBucketRange_join 0 240 244 248
    FCP.BFSSFixed52Independent.Generated.P0R240.range_zero FCP.BFSSFixed52Independent.Generated.P0R244.range_zero

theorem global_plane0_range248_256 : ActiveBucketRange 0 248 256 :=
  activeBucketRange_join 0 248 252 256
    FCP.BFSSFixed52Independent.Generated.P0R248.range_zero FCP.BFSSFixed52Independent.Generated.P0R252.range_zero

theorem global_plane0_range0_16 : ActiveBucketRange 0 0 16 :=
  activeBucketRange_join 0 0 8 16
    global_plane0_range0_8 global_plane0_range8_16

theorem global_plane0_range16_32 : ActiveBucketRange 0 16 32 :=
  activeBucketRange_join 0 16 24 32
    global_plane0_range16_24 global_plane0_range24_32

theorem global_plane0_range32_48 : ActiveBucketRange 0 32 48 :=
  activeBucketRange_join 0 32 40 48
    global_plane0_range32_40 global_plane0_range40_48

theorem global_plane0_range48_64 : ActiveBucketRange 0 48 64 :=
  activeBucketRange_join 0 48 56 64
    global_plane0_range48_56 global_plane0_range56_64

theorem global_plane0_range64_80 : ActiveBucketRange 0 64 80 :=
  activeBucketRange_join 0 64 72 80
    global_plane0_range64_72 global_plane0_range72_80

theorem global_plane0_range80_96 : ActiveBucketRange 0 80 96 :=
  activeBucketRange_join 0 80 88 96
    global_plane0_range80_88 global_plane0_range88_96

theorem global_plane0_range96_112 : ActiveBucketRange 0 96 112 :=
  activeBucketRange_join 0 96 104 112
    global_plane0_range96_104 global_plane0_range104_112

theorem global_plane0_range112_128 : ActiveBucketRange 0 112 128 :=
  activeBucketRange_join 0 112 120 128
    global_plane0_range112_120 global_plane0_range120_128

theorem global_plane0_range128_144 : ActiveBucketRange 0 128 144 :=
  activeBucketRange_join 0 128 136 144
    global_plane0_range128_136 global_plane0_range136_144

theorem global_plane0_range144_160 : ActiveBucketRange 0 144 160 :=
  activeBucketRange_join 0 144 152 160
    global_plane0_range144_152 global_plane0_range152_160

theorem global_plane0_range160_176 : ActiveBucketRange 0 160 176 :=
  activeBucketRange_join 0 160 168 176
    global_plane0_range160_168 global_plane0_range168_176

theorem global_plane0_range176_192 : ActiveBucketRange 0 176 192 :=
  activeBucketRange_join 0 176 184 192
    global_plane0_range176_184 global_plane0_range184_192

theorem global_plane0_range192_208 : ActiveBucketRange 0 192 208 :=
  activeBucketRange_join 0 192 200 208
    global_plane0_range192_200 global_plane0_range200_208

theorem global_plane0_range208_224 : ActiveBucketRange 0 208 224 :=
  activeBucketRange_join 0 208 216 224
    global_plane0_range208_216 global_plane0_range216_224

theorem global_plane0_range224_240 : ActiveBucketRange 0 224 240 :=
  activeBucketRange_join 0 224 232 240
    global_plane0_range224_232 global_plane0_range232_240

theorem global_plane0_range240_256 : ActiveBucketRange 0 240 256 :=
  activeBucketRange_join 0 240 248 256
    global_plane0_range240_248 global_plane0_range248_256

theorem global_plane0_range0_32 : ActiveBucketRange 0 0 32 :=
  activeBucketRange_join 0 0 16 32
    global_plane0_range0_16 global_plane0_range16_32

theorem global_plane0_range32_64 : ActiveBucketRange 0 32 64 :=
  activeBucketRange_join 0 32 48 64
    global_plane0_range32_48 global_plane0_range48_64

theorem global_plane0_range64_96 : ActiveBucketRange 0 64 96 :=
  activeBucketRange_join 0 64 80 96
    global_plane0_range64_80 global_plane0_range80_96

theorem global_plane0_range96_128 : ActiveBucketRange 0 96 128 :=
  activeBucketRange_join 0 96 112 128
    global_plane0_range96_112 global_plane0_range112_128

theorem global_plane0_range128_160 : ActiveBucketRange 0 128 160 :=
  activeBucketRange_join 0 128 144 160
    global_plane0_range128_144 global_plane0_range144_160

theorem global_plane0_range160_192 : ActiveBucketRange 0 160 192 :=
  activeBucketRange_join 0 160 176 192
    global_plane0_range160_176 global_plane0_range176_192

theorem global_plane0_range192_224 : ActiveBucketRange 0 192 224 :=
  activeBucketRange_join 0 192 208 224
    global_plane0_range192_208 global_plane0_range208_224

theorem global_plane0_range224_256 : ActiveBucketRange 0 224 256 :=
  activeBucketRange_join 0 224 240 256
    global_plane0_range224_240 global_plane0_range240_256

theorem global_plane0_range0_64 : ActiveBucketRange 0 0 64 :=
  activeBucketRange_join 0 0 32 64
    global_plane0_range0_32 global_plane0_range32_64

theorem global_plane0_range64_128 : ActiveBucketRange 0 64 128 :=
  activeBucketRange_join 0 64 96 128
    global_plane0_range64_96 global_plane0_range96_128

theorem global_plane0_range128_192 : ActiveBucketRange 0 128 192 :=
  activeBucketRange_join 0 128 160 192
    global_plane0_range128_160 global_plane0_range160_192

theorem global_plane0_range192_256 : ActiveBucketRange 0 192 256 :=
  activeBucketRange_join 0 192 224 256
    global_plane0_range192_224 global_plane0_range224_256

theorem global_plane0_range0_128 : ActiveBucketRange 0 0 128 :=
  activeBucketRange_join 0 0 64 128
    global_plane0_range0_64 global_plane0_range64_128

theorem global_plane0_range128_256 : ActiveBucketRange 0 128 256 :=
  activeBucketRange_join 0 128 192 256
    global_plane0_range128_192 global_plane0_range192_256

theorem global_plane0_range0_256 : ActiveBucketRange 0 0 256 :=
  activeBucketRange_join 0 0 128 256
    global_plane0_range0_128 global_plane0_range128_256

#print axioms global_plane0_range0_256

end
end FCP.BFSSFixed52Independent
